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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyRing HumaDutMemReadyStore
  HumaDutSqNextPermit HumaDutSqNextWb HumaDutSqNextControl HumaDutSqCursor HumaDutSqNormal
  HumaDutSqGates HumaDutModeEvent HumaDutContNextHistory HumaDutIrqWindow
  HumaDutRobDone HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDonePhysical
  HumaDutRobDoneCursor HumaDutRobDoneIndex HumaDutRobDonePort.
From Huma Require Import HumaDutMemReadyDone.
From Huma Require Import HumaDutMemReadyLoad HumaDutMemReadyHistory
  HumaDutMemReadyPermit HumaDutMemReadyAll.
Module MemReadyEnhanced.
Definition slot (s:nat->IFF) j i :=
  let st:=fst (s j) in
  rst st=true -> MemReadyDone.completed st i ->
  (StqProtocol.committing st i=true -> MemReadyPermit.accepted s j i ->
   MemReadyPermit.ready s j i) /\
  (LdEnable.valid st i=true -> MemReadyHistory.source s j i).
Lemma paired start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in
  DutTrace.guarded st (MemReady.port (MemReadyStore.pos i)) /\
  DutTrace.guarded st (MemReady.port (MemReadyLoad.pos i)) <-> slot s j i.
Proof.
  intros L I st. unfold slot,st.
  rewrite (MemReadyRing.on_trace _ _ _ _ _ L I),(MemReadyHistory.on_trace _ _ _ _ _ L I).
  split.
  - intros [S A] R _ . split;[|exact (A R)].
    intros C P. apply (proj1 (MemReadyPermit.readiness _ _ _ _ i L R)).
    apply (S R C). exact (proj2 (MemReadyPermit.permission _ _ _ _ _ L I R C) P).
  - intro M. split.
    + intros R C P. destruct (M R (MemReadyDone.store _ _ _ _ _ L I R C)) as [A _].
      apply (proj2 (MemReadyPermit.readiness _ _ _ _ i L R)).
      apply (A C). exact (proj1 (MemReadyPermit.permission _ _ _ _ _ L I R C) P).
    + intros R V. exact (proj2 (M R (MemReadyDone.load _ _ _ _ _ L I R V)) V).
Qed.
Theorem on_trace start env s j :
  DutTrace.legal start env s j ->
  let st:=fst (s j) in
  (forall u, (u<16)%nat -> DutTrace.guarded st (MemReady.port u)) <->
  (forall i, (i<8)%nat -> slot s j i).
Proof.
  intros L st. split.
  - intros D i I. apply (proj1 (paired _ _ _ _ _ L I)). split.
    + apply D. unfold MemReadyStore.pos. lia.
    + apply D. unfold MemReadyLoad.pos. lia.
  - intros V u U. set (i:=(u/2)%nat).
    pose proof (Nat.div_mod u 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as B. fold i in D.
    assert (I:(i<8)%nat) by lia.
    destruct (proj2 (paired _ _ _ _ _ L I) (V i I)) as [S A].
    assert (u=MemReadyStore.pos i \/ u=MemReadyLoad.pos i) as [E|E]
      by (unfold MemReadyStore.pos,MemReadyLoad.pos;lia).
    + rewrite E. exact S.
    + rewrite E. exact A.
Qed.
Theorem equivalent start env s j :
  DutTrace.legal start env s j ->
  (forall i, (i<8)%nat -> MemReadyAll.slot (fst (s j)) i) <->
  (forall i, (i<8)%nat -> slot s j i).
Proof.
  intro L. rewrite <- (MemReadyAll.on_trace _ _ _ _ L). exact (on_trace _ _ _ _ L).
Qed.
End MemReadyEnhanced.
