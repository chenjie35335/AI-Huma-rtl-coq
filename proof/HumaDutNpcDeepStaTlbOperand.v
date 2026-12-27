From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage HumaDutPipelineStoreReport
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutNpcDeepStaTlbStore
 HumaDutNpcDeepStaTlbLane HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbVaddr HumaDutNpcDeepStaTlbDispatchVA
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaRequest HumaDutStqStaFields
 HumaDutStqStaReg HumaDutStqStaReference HumaDutSeqCompare HumaDutStqFastTypeQPlain.
Module NpcDeepStaTlbOperand.
Import Bus NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge NpcDeepStaTlbRetire.
Definition issued env s j i a b m p:=
 StqStaStage.member_port p /\ trigger env s m p /\ links s j i m p /\
 StqStaReplay.hit env s (S m) (qid s j i) p=true /\
 exists t,S t=a /\ StqFastTypeQBWidthHistory.routed env s m p t b /\
 StqFastTypeQOrigin.kind (fst(s a)) b=6.
Definition total (s:nat->IFF) m p:=let st:=fst(s m) in
 (StqStaReg.sent st p StqStaReg.base + StqStaReg.sent st p StqStaReg.disp) mod 2^32.
Theorem origin init env s j i a b m p k n:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 last (sta env s j i) a j m p -> (S m<=k<j)%nat -> selected env s j i k n ->
 exists l,issued env s j i a b m l /\
 StqStaRequest.request_at env s k (path_at n)=total s m l.
Proof.
 intros L N B M R Y.
 assert (Z:forall l, StqStaStage.member_port l -> StqStaReplay.hit env s (S m) (qid s j i) l=true ->
   issued env s j i a b m l /\ StqStaReplay.va env s (S m) l=total s m l).
 { intros l P H. pose proof (proj1 M) as U.
   destruct (NpcDeepStaTlbVaddr.sends _ _ _ _ _ _ _ _ _ L B U P H) as [T X].
   split.
   - exact (conj P (conj T (conj X (conj H (NpcDeepStaTlbDispatchVA.dispatch _ _ _ _ _ _ _ m l L N B ltac:(lia) P T X))))).
   - destruct T as [G D]. unfold StqStaReplay.va. cbn [StqStaReplay.replay]. now rewrite G,D. }
 destruct (NpcDeepStaTlbVaddr.history _ _ _ _ _ _ _ _ _ _ _ L N B M R Y) as [[_ V]|[_ (l&P&H&_&_&V)]].
 - pose proof (proj1 (proj2 M)) as W. pose proof (proj1 (address_hit _ _ _ _ _ _ _ _ _ L B (proj1 M) W)) as P.
   assert (H:StqStaReplay.hit env s (S m) (qid s j i) p=true).
   { unfold sta,StqStaReplay.winner in W.
     repeat match type of W with context [if ?c then _ else _] => destruct c eqn:? end;
       inversion W;subst;assumption. }
   exists p. exact (conj (proj1 (Z p P H)) (eq_trans V (proj2 (Z p P H)))).
 - exists l. exact (conj (proj1 (Z l P H)) (eq_trans V (proj2 (Z l P H)))).
Qed.
Definition operands (s:nat->IFF) j m p:=
 let st:=fst(s m) in let after:=fst(s(S j)) in
 StqStaReg.sent st p StqStaReg.base=SeqCompare.a after /\
 StqStaReg.sent st p StqStaReg.disp=word after 21386.
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 (witness env s j k n \/ forall l,issued env s j i a b m l -> operands s j m l) /\
 NpcDeepStaTlbRetire.translated s j i k n.
Theorem reduce init env s j i:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 inputs env s j i -> NpcDeepStaTlbRetire.inputs env s j i.
Proof.
 intros L N X a b B m p M P T G k n R Y. destruct (X a b B m p M P T G k n R Y) as [A Z].
 split;[|exact Z]. destruct A as [A|A];[exact A|].
 destruct (origin _ _ _ _ _ _ _ _ _ _ _ L N B M R Y) as (l&Q&V).
 destruct (A l Q) as [E D]. left. unfold match_va. rewrite V. unfold total,StqStaReference.sum. now rewrite E,D.
Qed.
Theorem passes init env s j:DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 Priority.event (env j) (env(S j)) old i ->
 word old 89879=0 -> IrqWinner.admits old ->
 StqProtocol.stores (LoadHistory.key x)=true -> StqFastTypeQNoA.rv32im s j ->
 PipelineStoreReport.safe env s j -> inputs env s j i -> PhysicalEvent.passes (fst(s(S j))) 21.
Proof.
 intros L old i x E F I K N S0 Y. pose proof (DutEdge.previous _ _ _ _ L) as J.
 exact (NpcDeepStaTlbRetire.passes _ _ _ _ L K E F I N S0
   (reduce _ _ _ _ _ J (StqFastTypeQNoA.plain _ _ _ _ J N) Y)).
Qed.
End NpcDeepStaTlbOperand.
