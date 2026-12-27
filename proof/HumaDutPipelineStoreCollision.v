From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbVaddr HumaDutNpcDeepStaTlbDispatchVA
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaRequest HumaDutStqStaFields
 HumaDutStqStaReg HumaDutStqStaReference HumaDutSeqCompare HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepStaTlbOperand HumaDutNpcDeepStaTlbDispRetire.
From Huma Require Import HumaDutNpcDeepStaTlbBase HumaDutNpcDeepStaTlbRsIssue HumaDutPipelineWakeSource
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepStaTlbRsNames
 HumaDutNpcDeepStaTlbPrfMux HumaDutMatchPath HumaDutAddMove HumaDutStqDataVersion HumaDutStq.
From Huma Require Import HumaDutPipelineStoreWinner HumaDutPipelineStoreRound
 HumaDutPipelineWakeFind HumaDutPipelineWriteStall HumaDutNpcDeepStaTlbBusyStore.
From Huma Require Import HumaDutPipelineStoreBoth HumaDutNpcDeepLdFlush
 HumaDutStqStaMode HumaDutPipelineEpochMixed HumaDutWbRobRetained.
From Huma Require Import HumaDutNpcDeepStaTlbLdSafe HumaDutEdge.
From Huma Require Import HumaDutPipelineWriteResource HumaDutPipelineWriteDcl
 HumaDutPipelineEpochIssued HumaDutPipelineRetryGap HumaDutPipelineEpochWinner.
Module PipelineStoreCollision.
(* Check only recycled rows with a local retry and two actual returns.
   h is the retirement cycle. r is the earlier D-cache response cycle. *)
Definition overlap (s:nat->IFF) q r :=
 exists i l,(14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\
 PipelineWriteDcl.returned (fst(s r)) q i /\ PipelineWriteDcl.returned (fst(s r)) q l.
Definition isolated (s:nat->IFF) h := forall q u r,0<=q<64 ->
 (2<=u /\ u+8<=r /\ r+4<=h)%nat ->
 NpcDeepLdFlush.killed (fst(s u)) q=true ->
 (exists t l,(u<=t<u+5 /\ 14<=l<18)%nat /\
  PipelineRetryGap.trigger (fst(s t)) (fst(s(S t))) l=true) ->
 ~overlap s q r.
Lemma pair env s q j :
 PipelineStoreWinner.mixed env s q j \/ PipelineEpochIssued.confirmed env s q j ->
 overlap s q (S j).
Proof.
 intros [(i&l&k&r&W&_)|(k&r&i&l&[B [A [C _]]]&_ )].
 - destruct W as [[B [A [_ [D [_ [C _]]]]]] _].
   exists i,l. split;[lia|auto].
 - exists i,l. split;[lia|auto].
Qed.
Theorem clear env s h p n:isolated s h -> (p+3<=h)%nat ->
 PipelineStoreWinner.clear env s p n.
Proof.
 intros X T j q J Q V I D O R Y.
 destruct O as (k&b&i&l&t&u&A&[[B _] _]&_&_&[C _]&_&_&[_ G]&_).
 destruct (G u ltac:(lia)) as (w&m&Z&E).
 apply (X q u (S j) Q ltac:(lia) C).
 - exists w,m. split;[lia|apply PipelineRetryGap.trigger_ok;exact E].
 - apply (pair env). tauto.
Qed.
End PipelineStoreCollision.
