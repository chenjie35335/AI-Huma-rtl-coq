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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
Module PtwPublish.
Definition owner_i st := flag st 177462.
Definition authorized st c :=
  (hit st && negb (top st && HumaWalkChecker.dut_descend (raw st))) &&
  (channel c =? Z.b2z (owner_i st)).
Section Publish.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma done : B 177500 (negb (top st && HumaWalkChecker.dut_descend (raw st))).
Proof.
  destruct (controls _ _ H) as [A C].
  assert (D : HumaWalkChecker.dut_descend (raw st) = negb (bad st) && negb (enc st)).
  { unfold HumaWalkChecker.dut_descend,bad,enc.
    destruct (Z.testbit (raw st) 0), (Z.testbit (raw st) 1),
      (Z.testbit (raw st) 2), (Z.testbit (raw st) 3);reflexivity. }
  rewrite D.
  assert (F: B 328472 (if bad st then true else if enc st then flag st 328476 else negb (top st))).
  { assert (V:row_at cells 817 478 = Some (assignment 328472 1
      (VExprCond (node 177486) (RV.lit 1 1) (node 328467)))) by (vm_compute;reflexivity).
    destruct (bad st).
    - exact (ReadTree.select_bit _ _ H _ _ _ _ _ _ true true _ V A
      ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 328467 817 393 ltac:(vm_compute;auto)))).
    - assert (K:B 328466 (if enc st then flag st 328476 else negb (top st))).
      { pose proof (tap_bit _ _ H 328476 817 217 ltac:(vm_compute;auto)) as R.
        assert (M:row_at cells 817 305 = Some (assignment 328466 1
          (VExprCond (node 177487) (node 328476) (node 328465)))) by (vm_compute;reflexivity).
        destruct (enc st).
        + exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ M C R
            (tap_bit _ _ H 328465 812 702 ltac:(vm_compute;auto))).
        + pose proof (ReadTree.select_bit _ _ H 328463 811 430 177481 (RV.lit 1 0) (RV.lit 1 1)
              (top st) false true ltac:(vm_compute;reflexivity)
              (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto))
              ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as T.
          pose proof (pass _ _ H U 328464 812 401 177487 381100 328463 8 504 _
            ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) C T) as P.
          pose proof (pass _ _ H U 328465 812 702 177486 381101 328464 8 505 _
            ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A P) as Y.
          exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ M C R Y). }
      pose proof (pass _ _ H U 328467 817 393 177486 381102 328466 8 506 _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A K) as X.
      exact (ReadTree.select_bit _ _ H _ _ _ _ _ _ false true _ V A
        ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ X)). }
  assert (Leaf:B 328473 (negb (bad st) && (if enc st then negb (flag st 328476) else false))).
  { destruct (bad st).
    - exact (gate_drop _ _ H 328473 817 561 177486 328469 _ _ ltac:(vm_compute;reflexivity) A
       (tap_bit _ _ H 328469 817 477 ltac:(vm_compute;auto))).
    - pose proof (invert _ _ H 177499 817 304 (node 328476) _
       ltac:(vm_compute;reflexivity) (tap_bit _ _ H 328476 817 217 ltac:(vm_compute;auto))) as I.
      pose proof (ReadTree.select_bit _ _ H 328468 817 392 177487 (node 177499) (RV.lit 1 0)
       _ _ false ltac:(vm_compute;reflexivity) C (ReadTree.good_bit _ _ _ _ I)
       ltac:(split;[cbn;lia|reflexivity])) as J.
      pose proof (pass _ _ H U 328469 817 477 177486 381103 328468 8 507 _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A J) as Y.
      exact (gate_drop _ _ H 328473 817 561 177486 328469 _ _ ltac:(vm_compute;reflexivity) A Y). }
  pose proof (lor _ _ H 177500 817 647 (node 328472) (node 328473) _ _
     ltac:(vm_compute;reflexivity) F Leaf) as Y.
  destruct (bad st),(enc st),(top st),(flag st 328476);exact Y.
Qed.
Lemma dispatch c : (c=dtlb \/ c=itlb) -> push st c = authorized st c.
Proof.
  intro C.
  pose proof (land _ _ H 177501 817 729 (node 177479) (node 177500) (hit st) _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177479 812 389 ltac:(vm_compute;auto)) done) as P.
  assert (Owner:good d st 2 (node 177503) (if owner_i st then 2 else 1)).
  { split;[destruct (owner_i st);lia|].
    apply (compute d st H 177503 2 807 427
      (VExprBinOp VBinShl (RV.cast 2 (RV.lit 1 1)) (VExprBinOp VBinMul (node 177462) (RV.num 1)))
      _ ltac:(vm_compute;reflexivity)).
    pose proof (tap_bit _ _ H 177462 807 397 ltac:(vm_compute;auto)) as O.
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in O.
    rewrite O. unfold owner_i. destruct (flag st 177462);reflexivity. }
  destruct (LoadLogic.mux d st H 328458 817 812 2 177501 (node 177503) (RV.lit 2 0)
    _ _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) P Owner
    ltac:(split;[lia|reflexivity])) as [_ M].
  unfold ev,node in M;cbn [evalExpr] in M;fold (rd d st) in M.
  rewrite (proj1 (typed _ _ H 817 812 328458 2 ltac:(vm_compute;auto))) in M.
  unfold push,word,authorized. rewrite M.
  destruct C as [->| ->];destruct (hit st && negb (top st && HumaWalkChecker.dut_descend (raw st))),
    (owner_i st);reflexivity.
Qed.
End Publish.
End PtwPublish.
