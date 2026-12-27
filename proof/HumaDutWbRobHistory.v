From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
Module WbRobHistory.
Import WbRob WbRobEdge WbRobRetained.
Lemma tags start env snapshots j k n :
  DutTrace.legal start env snapshots k -> (j<=k)%nat -> (n<128)%nat ->
  unallocated snapshots j k n -> recorded_tag (fst (snapshots k)) n <> 0 ->
  (forall p, (j<=p<=k)%nat -> recorded_tag (fst (snapshots p)) n = recorded_tag (fst (snapshots k)) n) /\
  (forall p, (j<=p<k)%nat -> flag (fst (snapshots p)) PhysicalGuard.running = true).
Proof.
  induction k as [|k IH]; intros L J N U NZ.
  - split; intros p B; [replace p with O by lia;reflexivity|lia].
  - destruct (Nat.eq_dec j (S k)) as [Eq|Ne].
    + split; intros p B; [replace p with (S k) by lia;reflexivity|lia].
    + pose proof (WbRobTag.capture _ _ _ _ _ L N (U k ltac:(lia))) as C.
      destruct (flag (fst (snapshots k)) PhysicalGuard.running) eqn:R;[|contradiction].
      rewrite C in NZ. destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) N
        (fun m B => U m ltac:(lia)) NZ) as [T F].
      split; intros p B.
      * destruct (Nat.eq_dec p (S k)) as [->|D];[reflexivity|rewrite C;apply T;lia].
      * destruct (Nat.eq_dec p k) as [->|D];[exact R|apply F;lia].
Qed.
End WbRobHistory.
