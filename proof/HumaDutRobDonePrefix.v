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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneLanes.
Import RobPermit.
Module RobPrefix.
Definition prefix_pin i := nth i [58468;58575;58576;58577;58578;58579;58580;58581] 0.
Definition checked st (i:nat) := forall k, (k<=i)%nat -> ordinary st k.
Section Frame.
Variables d st:State.
Hypothesis H : observed d st.
Lemma test_prefix k p n e P i :
  implies_full d st 8 e P ->
  row_at cells p n = Some (eqn k (VExprUniOp VUniAnd e)) ->
  (P -> checked st i) -> implies_one d st k (checked st i).
Proof.
  intros X T A. destruct (Done.reduce _ _ H _ _ _ _ _ X T) as [x [R Q]].
  exists x. auto.
Qed.
Lemma prefix0 : implies_one d st (prefix_pin 0) (checked st 0).
Proof.
  destruct (lane0 _ _ H) as [x [R A]]. exists x. split;[exact R|].
  intros T k K. replace k with O by lia. auto.
Qed.
Lemma prefix1 : implies_one d st (prefix_pin 1) (checked st 1).
Proof.
  apply (test_prefix 58575 288 215 _ _ 1
    (Done.combine d st 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 6 ltac:(lia)) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 2 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix2 : implies_one d st (prefix_pin 2) (checked st 2).
Proof.
  apply (test_prefix 58576 288 217 _ _ 2
    (Done.combine d st 6 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 5 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 5 ltac:(lia)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 3 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix3 : implies_one d st (prefix_pin 3) (checked st 3).
Proof.
  apply (test_prefix 58577 288 219 _ _ 3
    (Done.combine d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 4 ltac:(lia)) (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane3 _ _ H)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 4 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix4 : implies_one d st (prefix_pin 4) (checked st 4).
Proof.
  apply (test_prefix 58578 288 221 _ _ 4
    (Done.combine d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 3 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 3 ltac:(lia)) (Done.leaf d st _ _ (lane4 _ _ H))) (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane3 _ _ H)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 5 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix5 : implies_one d st (prefix_pin 5) (checked st 5).
Proof.
  apply (test_prefix 58579 288 223 _ _ 5
    (Done.combine d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 2 ltac:(lia)) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane5 _ _ H)) (Done.leaf d st _ _ (lane4 _ _ H)))) (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane3 _ _ H)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 6 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix6 : implies_one d st (prefix_pin 6) (checked st 6).
Proof.
  apply (test_prefix 58580 288 225 _ _ 6
    (Done.combine d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.pad d st 1 ltac:(lia)) (Done.leaf d st _ _ (lane6 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane5 _ _ H)) (Done.leaf d st _ _ (lane4 _ _ H)))) (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane3 _ _ H)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 7 (destruct k; [tauto|]). lia.
Qed.
Lemma prefix7 : implies_one d st (prefix_pin 7) (checked st 7).
Proof.
  apply (test_prefix 58581 288 227 _ _ 7
    (Done.combine d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane7 _ _ H)) (Done.leaf d st _ _ (lane6 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane5 _ _ H)) (Done.leaf d st _ _ (lane4 _ _ H)))) (Done.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane3 _ _ H)) (Done.leaf d st _ _ (lane2 _ _ H))) (Done.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (Done.leaf d st _ _ (lane1 _ _ H)) (Done.leaf d st _ _ (lane0 _ _ H)))))
    ltac:(vm_compute;reflexivity)).
  intros A k K. do 8 (destruct k; [tauto|]). lia.
Qed.
Lemma bits i : (i<8)%nat -> implies_one d st (prefix_pin i) (checked st i).
Proof. intro I. do 8 (destruct i; [first [exact prefix0|exact prefix1|exact prefix2|exact prefix3|exact prefix4|exact prefix5|exact prefix6|exact prefix7]|]). lia. Qed.
End Frame.
End RobPrefix.
