From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutArithmetic HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultVector HumaDutFaultFetch HumaDutFaultMemory
 HumaDutFaultSystem HumaDutFaultBranch HumaDutFaultEcall HumaDutSequential HumaDutFetchLine
 HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultPage HumaDutFaultData HumaDutStqProtocol
 HumaDutLoadHistory HumaDutRefinement HumaDutFetchValid.
From Huma Require Import HumaDutPtwNextLineRecords HumaDutPtwNextInputs
 HumaDutWalkNext HumaDutPtwNextRefFault HumaDutPtwNextRefChild HumaDutPtwNextRefRoot
 HumaDutPtwNextPhysical HumaDutPtwNextRefResult HumaDutWalkNextGate HumaDutWalkNextMode
 HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineStoreFault HumaDutPipelineWidth
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutFaultArithmetic
 HumaDutPipelineIntegerReport HumaDutPipelineDirect HumaDutPipelineNormal.
From Huma Require Import HumaDutPipelineEnable HumaDutPipelineStore HumaDutIrqExact
 HumaDutLdEnable HumaDutCsrIrq HumaDutKnownMismatch HumaDutPtwNextAccess HumaDutStqFastTypeStore.
Module PipelineFetchReport.
Definition root old i:=bitSlice (WalkNext.fetch old i) 32 64.
Definition child old i:=bitSlice (WalkNext.fetch old i) 0 32.
Definition accepts old i :=
 let p:=word old 235493 in let r:=root old i in let c:=child old i in
 if PtwLineRecords.enabled old then
  (PtwRefFault.table r && PtwRefFault.check c false p) || PtwRefFault.check r true p
 else true.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Lemma selected : NpcFetch.fetched st=accepts old i.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PtwLineRecords.capture _ _ _ _ L) as [M [_ U]].
 change (WalkGate.enabled_i st=PtwLineRecords.enabled old) in U.
 change (word st 232776=word old 235493) in M.
 pose proof (PtwInputs.selected _ _ _ _ true L) as X.
 change (word st 104445=root old i) in X.
 pose proof (PtwPhysical.selected _ _ _ _ L) as Y.
 change (word st 104515=child old i) in Y.
 destruct (PtwRefRoot.circuit d st H) as [A B].
 unfold NpcFetch.fetched,NpcFetch.vm,NpcFetch.valid_page,accepts.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (WalkGate.satp_bits d st H))),U.
 rewrite (proj2 (PtwPhysical.circuit d st H)),A,B,(PtwRefChild.circuit d st H),M,X,Y.
 reflexivity.
Qed.
Theorem translated m : PtwLineRecords.enabled old=true ->
 word old 235493=PtwAccess.PA.mode_code m ->
 (accepts old i=true <->
 PtwRefResult.valid (root old i) (child old i) m=true /\
 PtwRefResult.supported (root old i) (child old i)=true).
Proof.
 intros V M. unfold accepts. rewrite V,M,!PtwRefFault.shape,PtwRefResult.fold_result.
 apply andb_true_iff.
Qed.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Lemma irq : word st 208728=0.
Proof. exact (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)). Qed.
Lemma required : word st 99521=0 -> accepts old i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. rewrite <-selected.
 exact (NpcFetch.page_checked d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) irq).
Qed.
Lemma integer_clear : GprPositiveLookup.encoding x -> accepts old i=true -> OrdinaryEntry.clear old st.
Proof.
 intros K V. rewrite <-selected in V. refine (conj F (conj I _)).
 apply (FaultArithmetic.clear _ _ _ _ L E irq V).
 rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact K.
Qed.
Theorem integer25 : GprPositiveLookup.encoding x ->
 (PhysicalEvent.passes st 25 <-> accepts old i=true).
Proof.
 intro K. unfold st. rewrite (PipelineStoreFault.ordinary _ _ _ _ L E F I).
 exact (conj required (fun V => proj2 (proj2 (integer_clear K V)))).
Qed.
Theorem store25 : StqProtocol.stores (LoadHistory.key x)=true ->
 (PhysicalEvent.passes st 25 <-> accepts old i=true /\ FaultData.aligned st /\ FaultData.permitted st=true).
Proof.
 intro K. pose proof (PipelineStoreFault.ordinary _ _ _ _ L E F I) as R. fold st in R. rewrite R.
 enough (G:accepts old i=true -> (word st 99521=0 <-> FaultData.aligned st /\ FaultData.permitted st=true)).
 { split;[intro Z;exact (conj (required Z) (proj1 (G (required Z)) Z))|intros [V D];exact (proj2 (G V) D)]. }
 intro V. rewrite <- selected in V.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 destruct (FaultFetch.clear d st H A irq V) as [B _].
 apply (FaultData.vector _ _ H A B). right.
 unfold LoadDecode.store,hit. rewrite LoadHistory.canonical.
 pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite B in Y.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 unfold st,i in Y. rewrite (FetchLine.previous _ _ _ _ _ L J),(Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) in Y.
 unfold st. rewrite Y, <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact K.
Qed.
Lemma clear25 : PhysicalEvent.passes st 25 -> OrdinaryEntry.clear old st.
Proof.
 intro A. exact (conj F (conj I (proj1 (PipelineStoreFault.ordinary _ _ _ _ L E F I) A))).
Qed.
Theorem normal n : PipelineNormal.request env s j i x ->
 PhysicalEvent.passes st 25 -> (n<2 \/ 12<=n<=70)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> ~KnownMismatch.seip env s j i)).
Proof.
 intros D A R. rewrite <-KnownMismatch.seip_iff.
 exact (PipelineNormal.passes_iff _ _ _ _ L E N (clear25 A) D n R).
Qed.
Theorem arithmetic n : GprPositiveLookup.encoding x -> accepts old i=true ->
 (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((69<=n)%nat -> PipelineIntegerReport.distinct_sources s j i x \/ PipelineDirect.free s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 intros K V R U. destruct (le_dec n 68) as [Small|Large].
 - exact (PipelineIntegerReport.controls _ _ _ _ L N E (integer_clear K V) K n ltac:(lia)).
 - refine (PipelineIntegerReport.priority_clear _ _ _ _ L N E _ (integer_clear K V) n R).
   apply PipelineIntegerReport.base;[exact K|].
   destruct (U ltac:(lia)) as [D|D];[apply PipelineIntegerReport.share|apply PipelineDirect.independent];exact D.
Qed.
Theorem store n : StqProtocol.stores (LoadHistory.key x)=true ->
 accepts old i=true -> FaultData.aligned st -> FaultData.permitted st=true ->
 (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((n<>18%nat /\ n<>22%nat /\ (n<62)%nat) -> PipelineStore.inputs env s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 intros K V A D R U.
 pose proof (proj2 (store25 K) (conj V (conj A D))) as P.
 assert (C:CsrIrq.arbitration old st).
 { split;[exact (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)|].
   intro. pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
   unfold LdEnable.trap in T. apply orb_false_iff in T as [_ W].
   unfold flag. rewrite (proj2 (proj2 (clear25 P))). exact W. }
 destruct (le_dec 62 n) as [G|G].
 - refine (PipelineNormal.registers _ _ _ _ L E N (clear25 P) n ltac:(lia) _).
   left. exact (StqFastTypeStore.store_opcode _ K).
 - destruct (Nat.eq_dec n 18) as [->|H].
   + apply (PipelineEnable.checker18 _ _ _ _ L N). intro. split;[exact C|].
     intro. right. exact (conj K F).
   + destruct (Nat.eq_dec n 22) as [->|B].
     * exact (PipelineWidth.checker22 _ _ _ _ L N (fun _=>C)).
     * apply (proj2 (normal n (or_intror (or_intror (conj K (U ltac:(lia))))) P ltac:(lia))).
       intros Z. lia.
Qed.
End Report.
End PipelineFetchReport.
