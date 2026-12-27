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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutReadRoute HumaDutLdClass.
From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutPtwNextInputs HumaDutWalkNext HumaDutWalkNextGate HumaDutIrqWinner
 HumaDutOrdinaryEntry HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutLdFault HumaDutStqStaMode HumaDutWalkNextGate HumaDutPtwNextInputs
 HumaDutWalkNext HumaDutPipelineAddress HumaDutPipelineStore HumaDutStqFastTypeQBSingleChecker.
Module PipelineDataReport.
Definition writable old st i :=
 if StqStaMode.direct old then true else
 PtwDataPermit.pair (bitSlice (WalkNext.data old i) 65 97) (word st 104328)
    (StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege) (word old 235490) true.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Lemma mode :
 word st 212758=StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege /\
 word st 232778=word old 235490.
Proof.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (Frame.at_edge _ _ _ _ L) as [f G].
 pose proof (EdgeRetire.capture d old st 232778 32 235490 846 812 848 849
  H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as A.
 pose proof (EdgeRetire.capture d old st 232776 2 235493 846 810 848 852
  H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as B.
 split;[|unfold word;rewrite A;reflexivity].
 pose proof (StqStaMode.mode_value f st G _ _ _ (proj2 StqStaMode.checked)) as M.
 change (word st 212758=StqStaMode.effective st StqStaMode.prev_status StqStaMode.prev_priv) in M.
 rewrite M.
 assert (R:word st 232778=word old 235490) by (unfold word;rewrite A;reflexivity).
 assert (Q:word st 232776=word old 235493) by (unfold word;rewrite B;reflexivity).
 change ((if bitSlice (word st 232778) 17 18=?1 then bitSlice (word st 232778) 11 13 else word st 232776)=StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege).
 rewrite R,Q. reflexivity.
Qed.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma permission : PipelineFetchReport.accepts old i=true -> FaultData.aligned st ->
 FaultData.permitted st=writable old st i.
Proof.
 intros V A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
 destruct (FaultFetch.clear d st H Act (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) V) as [B _].
 assert (S0:LoadDecode.store st=true).
 { unfold LoadDecode.store,hit. rewrite LoadHistory.canonical.
   pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y. rewrite B in Y.
   rewrite Y. unfold st,i. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N). exact K. }
 assert (M:LdClass.memory st) by (right;exact S0).
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))),Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 rewrite (PtwDataPermit.circuit d st H Act).
 unfold PtwDataPermit.allowed,LoadDecode.writing,writable.
 rewrite B,S0,T,X,(proj1 mode),(proj2 mode). destruct (StqStaMode.direct old);reflexivity.
Qed.
Theorem store25 : PhysicalEvent.passes st 25 <->
 PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\ writable old st i=true.
Proof.
 unfold st. rewrite (PipelineFetchReport.store25 _ _ _ _ L E N F I K). fold st old i.
 split;intros [V [A R]];refine (conj V (conj A _)).
 - rewrite <- (permission V A). exact R.
 - rewrite (permission V A). exact R.
Qed.
Theorem outputs : PipelineFetchReport.accepts old i=true -> FaultData.aligned st ->
 writable old st i=true ->
 DutTrace.signal st 103987 1 1 /\ StqFastTypeQBSingleChecker.masks old st i.
Proof.
 intros V A W. rewrite <- (permission V A) in W.
 exact (conj (PipelineStoreMasks.enable _ _ _ _ L E N F I K)
             (PipelineStoreMasks.masks _ _ _ _ L E N F I K V A W)).
Qed.
Theorem priority n : PipelineFetchReport.accepts old i=true -> FaultData.aligned st ->
 writable old st i=true ->
 (17<=n<=24 \/ 62<=n<=70)%nat ->
 (n=21%nat -> PipelineAddress.response_ok env s j i) ->
 (n=23%nat -> bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 intros V A W. rewrite <- (permission V A) in W.
 exact (PipelineStorePorts.priority _ _ _ _ L E N F I K V A W n).
Qed.
End Report.
End PipelineDataReport.
