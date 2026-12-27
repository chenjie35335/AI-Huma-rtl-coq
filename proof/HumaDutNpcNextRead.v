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
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
From Huma Require Import HumaDutNpcNextCapture HumaDutRobDonePhysical HumaDutSqNextEntries
 HumaDutSqNextFields HumaDutRobDonePort HumaDutRobDoneCursor.
Module NpcNextRead.
Import ReadZero NpcNextStage NpcNextCapture.
Lemma target d st i : observed d st -> RobCursor.valid st -> (i<8)%nat ->
  Npc.target st i = diag st (RobPhysical.index st i).
Proof.
  intros H V I.
  change (bitSlice (word st (Dest.row i)) 114 146 = diag st (RobPhysical.index st i)).
  rewrite (RobPhysical.read _ _ _ H V I).
  pose proof (proj1 (RobPort.coordinates st i V I)) as N.
  change (RobPhysical.index st i < 128)%nat in N.
  set (n:=RobPhysical.index st i) in *.
  assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  unfold diag, physical, RobIndex.phy_idx.
  replace (256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) - 14)
    with (SqNextEntries.start (n mod 8) (n/8)+5).
  - exact (SqNextFields.read d st H (n mod 8) (n/8) 114 (SqNextEntries.start (n mod 8) (n/8)+5) 32 B L eq_refl).
  - change (256601 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) + 5 =
      256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8) - 14). lia.
Qed.
Definition quiet st n r :=
  preserved st r /\ NpcNextPort.hit st false (Z.of_nat n) = false /\
  NpcNextPort.hit st true (Z.of_nat n) = false /\
  word st (id (low (branches r))) = diag st n.
Lemma hold st after n r :
  PrfEdge.timing st after -> valid n r -> (n<128)%nat ->
  quiet st n r -> diag after n = diag st n.
Proof.
  intros M V N [P [F [T R]]]. rewrite (clock _ _ _ _ M V P).
  destruct M as (d & a & H & U & _).
  destruct (proj1 V) as [L [A B]].
  pose proof (bypass _ _ H _ _ _ _ _ A ltac:(lia) F (get _ _ H _ _ _ _ L)) as X.
  pose proof (bypass _ _ H _ _ _ _ _ B ltac:(lia) T X) as Y.
  destruct B as [_ [_ [_ [_ G]]]]. rewrite <- R.
  exact (UValue.pin_value _ _ H _ _ _ _ (width_of _ _ _ G) (proj2 Y)).
Qed.
End NpcNextRead.
