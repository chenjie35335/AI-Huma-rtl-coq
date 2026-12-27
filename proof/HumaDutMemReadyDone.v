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
Module MemReadyDone.
Definition completed st i :=
  forall k, (k<=i)%nat ->
  (RobPhysical.index st k<128)%nat /\
  word st (Dest.row k)=RobPhysical.entry st (RobPhysical.index st k) /\
  RobIndex.phy_pending st (RobPhysical.index st k)=0 /\ Done.ready st k.
Section Frame.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prefix i : (i<8)%nat -> EdgeRetire.rob_valid st i=1 -> CsrIrq.taken st=false ->
  forall k,(k<=i)%nat -> Done.ready st k.
Proof.
  intros I V T. assert (W:flag st 58457=true).
  { destruct (flag st 58457) eqn:E;[reflexivity|].
    unfold EdgeRetire.rob_valid in V. apply Z.eqb_eq in V.
    rewrite Reclaim.extract,(IrqWindow.blocked d st H E),Z.bits_0 in V by lia. discriminate. }
  pose proof (proj2 (RobGrant.window _ _ H W)) as B.
  unfold EdgeRetire.rob_valid in V. apply Z.eqb_eq in V.
  rewrite Reclaim.extract,(RobGrant.single_mask _ _ H),T in V by lia.
  destruct (flag st 58453) eqn:F.
  - assert (i=O) by (do 8 (destruct i;[reflexivity || discriminate|]);lia).
    intros k K. replace k with O by lia. split;[exact B|exact (proj1 (RobGrant.head _ _ H F))].
  - destruct (RobDone.prefix_bit _ _ H i I V) as [_ A].
    intros k K. exact (proj1 (proj1 (proj1 (A k K)))).
Qed.
End Frame.
Lemma actual start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in rst st=true ->
  EdgeRetire.rob_valid st i=1 -> CsrIrq.taken st=false -> completed st i.
Proof.
  intros L I st R V T k K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (prefix d st H i I V T k K) as P.
  assert (J:(k<8)%nat) by lia.
  assert (C:RobCursor.valid st).
  { destruct j;[unfold st in R;now rewrite (ContHistory.reset_initial _ _ _ L) in R|
    exact (RobCursor.on_trace _ _ _ _ L)]. }
  split;[exact (proj1 (RobPort.coordinates _ _ C J))|].
  split;[exact (RobPhysical.read _ _ _ H C J)|].
  split;[rewrite <- (RobPhysical.pending d st k H C J);exact (proj2 P)|exact P].
Qed.
Lemma load start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in rst st=true -> LdEnable.valid st i=true -> completed st i.
Proof.
  intros L I st R V. unfold LdEnable.valid,LdEnable.trap in V.
  rewrite !andb_true_iff,Z.eqb_eq,negb_true_iff,orb_false_iff in V.
  destruct V as [[A _] [B _]]. exact (actual _ _ _ _ _ L I R A B).
Qed.
Lemma store start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in rst st=true -> StqProtocol.committing st i=true -> completed st i.
Proof.
  intros L I st R V. unfold StqProtocol.committing,StqCommit.rob_store,HumaStore.is_store in V.
  rewrite !andb_true_iff,negb_true_iff in V.
  destruct V as [[A _] B]. apply Z.eqb_eq in A.
  refine (actual _ _ _ _ _ L I R A _). fold st.
  destruct (CsrIrq.taken st) eqn:T;[|reflexivity].
  assert (X:LdEnable.trap st=true) by (unfold LdEnable.trap;now rewrite T).
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  unfold Stq.flush in B. rewrite (ModeEvent.flush d st H X) in B. discriminate.
Qed.
End MemReadyDone.
