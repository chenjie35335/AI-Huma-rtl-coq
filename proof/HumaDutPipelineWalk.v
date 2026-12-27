From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutEdge.
Import Bus.
From Huma Require Import HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutPriority HumaDutPc.

From Huma Require Import HumaDutWalkNextGate.

Import WalkGate LoadLogic.
From Huma Require Import HumaDutPtwNextQuery.
Import PtwQuery.
From Huma Require Import HumaDutPtwNextRecords.
From Huma Require Import HumaDutPtwNextRetire.

From Huma Require Import HumaDutPtwNextAccess HumaDutReadRoute.

From Huma Require Import HumaDutPtwNextRefRecords.
From Huma Require Import HumaDutPtwNextLineRecords HumaDutLoadDecode HumaDutPtwNextAccess.

From Huma Require Import HumaDutPtwNextDReady.

From Huma Require Import HumaDutPtwNextQuery HumaDutFrontWalk.
From Huma Require Import HumaDutPtwNextRecords.
From Huma Require Import HumaDutFrontTranslation HumaDutFrontCarryRetired HumaDutFrontContext HumaDutStqStaMode HumaDutStqFastTypeQNoA HumaDutPipelineWidth HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeStore HumaDutLoadHistory HumaDutLoadFetch HumaDutStqProtocol HumaDutSequential HumaDutFetchLine HumaDutEdgeRetire HumaDutPriority HumaDutEdge.
Module PipelineWalk.
Import PtwAccess.
Definition bare st:= (bitSlice (word st 235481) 31 32 =? 1)=false.
Definition page env (s:nat->IFF) j i u := exists m v,
 word (fst(s j)) 235493=PA.mode_code m /\ PtwLineRecords.source env s u v /\
 PtwLineRecords.tags (fst(s j)) i (fst(s v)) /\ PtwRefRecords.representable (fst(s v)) m.
Definition fetch env (s:nat->IFF) j i := PtwLineRecords.enabled (fst(s j))=true ->
 forall h k t u, PtwRetire.chain env s j h k t -> PtwRetire.latest s t u -> page env s j i u.
Definition access x := x mod 128=3 \/ x mod 128=35.
Definition data env (s:nat->IFF) j i x := access x -> StqStaMode.direct (fst(s j))=false ->
 PtwDReady.source env s j \/ PtwRecords.path s j i false.
Definition request env s j i x := fetch env s j i /\ data env s j i x.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma data_request : PtwQuery.request st false=true -> access x /\ StqStaMode.direct old=false.
Proof.
 change (flag st 209290 && WalkGate.enabled_d st=true -> access x /\ StqStaMode.direct old=false).
 rewrite andb_true_iff. intros [Mem En]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Active.
 split.
 - pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_logic d st H Active))) as Dec.
   rewrite Dec in Mem. unfold LoadDecode.memory in Mem. apply andb_true_iff in Mem as [Ac M].
   unfold LoadDecode.store,LoadDecode.load,LoadLogic.hit in M.
   pose proof (LoadFetch.fetch _ _ _ _ L Active) as F. fold st i in F. rewrite LoadHistory.canonical,F,Ac in M.
   change (StqProtocol.stores (LoadHistory.key (LoadFetch.raw st i)) || LoadHistory.loads (LoadHistory.key (LoadFetch.raw st i))=true) in M.
   pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I. unfold st in M.
   rewrite (FetchLine.previous _ _ _ _ _ L I),(Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) I) in M.
   unfold access,x,i. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
   apply orb_true_iff in M as [S0|Q];[right;exact (StqFastTypeStore.store_opcode _ S0)|left;exact(StqFastTypeStore.load_opcode _ Q)].
 - rewrite <- (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))) in En.
   unfold st in En. rewrite (StqStaMode.synced _ _ _ _ L) in En.
   exact (proj1 (negb_true_iff _) (proj2 (proj1 (andb_true_iff _ _) En))).
Qed.
Lemma context t u : FrontWalk.lookup env s j t u ->
 FrontContext.context (fst(s u))=FrontContext.context old.
Proof.
 intros (_&_&C&_). rewrite <- C. exact (FrontCarryRetired.issued _ _ _ _ L E N).
Qed.
Lemma bypass : bare old -> FrontTranslation.memory env s j.
Proof.
 intro B. left. split;[exact B|right].
 pose proof (f_equal (@fst Z Z) (FrontCarryRetired.issued _ _ _ _ L E N)) as A.
 change (word (FrontWalk.issued env s j) 235481=word old 235481) in A.
 change (bare (FrontWalk.issued env s j)). unfold bare. now rewrite A.
Qed.
Lemma memory : request env s j i x -> FrontTranslation.memory env s j.
Proof.
 intros [Fetch Data]. pose proof (FrontCarryRetired.issued _ _ _ _ L E N) as C.
 unfold FrontContext.context in C. injection C as Sat Mode.
 change (word (FrontWalk.issued env s j) 235493=word old 235493) in Mode.
 destruct (bitSlice (word old 235481) 31 32 =?1) eqn:B;[|exact (bypass B)].
 right. split.
 - destruct (PtwQuery.request st false) eqn:Req.
   + destruct (data_request Req) as [Op D]. exact (Data Op D).
   + right. intro Q. change (PtwQuery.request st false=true) in Q. rewrite Req in Q. discriminate.
 - intros t u Lookup. unfold FrontWalk.translation. fold old.
   destruct (PtwLineRecords.enabled old) eqn:On.
   + destruct Lookup as (_&(h&k&p&Chain&_)&_&_&Latest&_).
     destruct (Fetch On h k t u Chain Latest) as (m&v&M&S0&T&R).
     exists m,v. rewrite Mode. exact (conj M (conj S0 (conj T (conj M R)))).
   + left. rewrite Mode. unfold PtwLineRecords.enabled in On. rewrite B in On.
     change ((word old 235493<?3)=false) in On. apply Z.ltb_ge in On.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
     pose proof (proj1 (PhysicalPc.get d old H 235493 2 848 852 ltac:(vm_compute;auto))) as Range.
     change (0<=word old 235493<4) in Range. lia.
Qed.
Lemma machine : word old 235493=3 -> (access x -> StqStaMode.direct old=true) ->
 FrontTranslation.memory env s j.
Proof.
 intros M D. apply memory. split.
 - unfold fetch,PtwLineRecords.enabled. fold old. rewrite M,andb_false_r. discriminate.
 - intros A Q. fold old in Q. rewrite (D A) in Q. discriminate.
Qed.
End Step.
End PipelineWalk.
