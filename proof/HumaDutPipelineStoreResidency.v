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
From Huma Require Import HumaDutPipelineStoreCollision HumaDutPipelineEpochBoot
 HumaDutPipelineRetryKept HumaDutPipelineWriteContest HumaDutPipelineWritePressure
 HumaDutLdOwnerUpdate HumaDutPipelineWriteCount HumaDutPipelineRetry.
Module PipelineStoreResidency.
Import PipelineStoreCollision.
Definition held (s:nat->IFF) q u i :=
 forall a,(u<=a<u+8)%nat -> PipelineWritePressure.occupied (fst(s a)) q i.
Definition retry (s:nat->IFF) i u :=
 exists a l,(u<=a<u+(i-12) /\ 14<=l<=i)%nat /\
 PipelineRetryGap.trigger (fst(s a)) (fst(s(S a))) l=true.
Definition recycled (s:nat->IFF) q u r :=
 exists t,(u+5<=t /\ t+3<=r)%nat /\ LdOwnerUpdate.allocated (fst(s t)) q=true /\
 (forall a,(u<=a<t)%nat -> LdOwnerUpdate.allocated (fst(s a)) q<>true) /\
 PipelineWriteCount.capacity s u q t.
Definition protected (s:nat->IFF) h :=
 forall q u r,0<=q<64 -> (8<=u /\ u+8<=r /\ r+4<=h)%nat ->
 NpcDeepLdFlush.killed (fst(s u)) q=true ->
 (exists i,(14<=i<18)%nat /\ held s q u i /\ retry s i u) ->
 recycled s q u r -> ~overlap s q r.
Lemma no_kill s h:
 (forall q u,0<=q<64 -> (8<=u /\ u+12<=h)%nat -> NpcDeepLdFlush.killed (fst(s u)) q=false) ->
 protected s h.
Proof. intros K q u r Q T C. exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym C) (K q u Q ltac:(lia)))). Qed.
Lemma draining s h:
 (forall i u,(14<=i<18 /\ 8<=u /\ u+12<=h)%nat ->
  exists a,(u<=a<u+8)%nat /\ PipelineRetry.pending (fst(s a)) i=false) ->
 protected s h.
Proof.
 intros K q u r Q T C (i&I&W&_).
 destruct (K i u ltac:(lia)) as (a&A&B). exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym (proj1 (W a A))) B)).
Qed.
Definition pattern (s:nat->IFF) q r:=
 exists u,(8<=u /\ u+8<=r)%nat /\ NpcDeepLdFlush.killed (fst(s u)) q=true /\
 (exists i,(14<=i<18)%nat /\ held s q u i /\ retry s i u) /\
 recycled s q u r /\ overlap s q r.
Theorem necessary init env s r q:
 DutTrace.legal init env s r -> StqFastTypeQPlain.no_atomic s r -> 0<=q<64 ->
 PipelineWriteResource.exposure env s q r -> pattern s q r.
Proof.
 intros L N Q O.
 destruct O as (k&b&i&l&t&u&A&B&_&Alloc&[C _]&No&_&[_ G]&Cap&Banks).
 pose proof (PipelineEpochBoot.first init env s r q k i L N Q ltac:(lia)
  (PipelineWriteContest.claim _ _ _ _ _ (proj1 B))) as K.
 exists u. split;[lia|]. split;[exact C|]. split.
 - exists i. split;[lia|]. split.
   + intros a U. pose proof (proj1 (proj2 (proj2 (proj2 B)) a ltac:(lia))) as H.
     split;[|exact H]. exact (PipelineRetryKept.kept _ _ _ _ i q
       (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) ltac:(lia) ltac:(lia) H).
   + destruct (G u ltac:(lia)) as (w&m&Z&E). exists w,m.
     split;[lia|apply PipelineRetryGap.trigger_ok;exact E].
 - split.
   2:{ destruct Banks as (a&f&c&d&D&E&F&_). exists a,f. auto. }
   exists t. split;[lia|]. split;[exact Alloc|]. split;[|exact Cap].
   intros a U H. apply (No a ltac:(lia)). now right.
Qed.
Theorem excludes s h r q: protected s h -> (r+4<=h)%nat -> 0<=q<64 -> ~pattern s q r.
Proof.
 intros X T Q (u&B&C&A&R&O). exact (X q u r Q ltac:(lia) C A R O).
Qed.
Theorem clear init env s h p n : DutTrace.legal init env s (S h) ->
 StqFastTypeQPlain.no_atomic s (S h) -> protected s h -> (p+3<=h)%nat ->
 PipelineStoreWinner.clear env s p n.
Proof.
 intros L N X T j q J Q V I D O R Y.
 apply (excludes s h (S j) q X ltac:(lia) Q).
 exact (necessary _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
    ltac:(intros a b U;apply N;lia) Q O).
Qed.
End PipelineStoreResidency.
