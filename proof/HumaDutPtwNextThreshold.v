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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
Module PtwThreshold.
Definition payload st := word st 160008.
Definition level st := (bitSlice (payload st) 28 29 =? 1).
Definition hi := Tap 160008 29 (Some 28) 406 679.
Definition scale := VExprBinOp VBinMul (sign (RV.num 10))
   (sign (join 32 1 (RV.lit 31 0) (tap_expr 1 hi))).
Definition amount := VExprBinOp VBinAdd (sign (RV.num 12)) (sign (node 160112)).
Definition compare (n:nat) := VExprBinOp VBinLt (sign (RV.num (12+Z.of_nat n))) (sign (node 160113)).
Lemma cert :
  row_at cells 413 67=Some (assignment 160112 32 scale) /\
  row_at cells 415 889=Some (assignment 160113 32 amount).
Proof. vm_compute;split;reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma scaled : rd d st 160112=value 32 (if level st then 10 else 0).
Proof.
  pose proof (RobFlags.bit_at d st H hi ltac:(vm_compute;repeat constructor;discriminate)) as A.
  change (ev d st (tap_expr 1 hi)=value 1 (Z.b2z (level st))) in A.
  apply (compute _ _ H _ _ _ _ _ _ (proj1 cert)).
  unfold ev,RV.resize,RV.cast,scale,sign,join. unfold RV.cast. cbn [evalExpr].
  unfold ev in A. rewrite A. destruct (level st);reflexivity.
Qed.
Lemma size : rd d st 160113=value 32 (if level st then 22 else 12).
Proof.
  pose proof scaled as A. apply (compute _ _ H _ _ _ _ _ _ (proj2 cert)).
  unfold ev,RV.resize,RV.cast,amount,sign,node. cbn [evalExpr].
  unfold rd in A. rewrite A. destruct (level st);reflexivity.
Qed.
Lemma select_bit n k p q : (n<10)%nat -> row_at cells p q=Some (assignment k 1 (compare n)) ->
  PhysicalGuard.read d st k (level st).
Proof.
  intros N C. pose proof size as A. apply (compute _ _ H _ _ _ _ _ _ C).
  unfold ev,RV.resize,RV.cast,compare,sign,node. cbn [evalExpr]. unfold rd in A. rewrite A.
  do 10 (destruct n;[destruct (level st);reflexivity|]);lia.
Qed.
End Logic.
End PtwThreshold.
