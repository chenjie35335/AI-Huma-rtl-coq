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
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
Module TrapPriority.
Import RobFlags.
Definition triple := row 0 13.
Definition pages st := pick st 3 triple.
Definition req :=
  join 12 10 (join 2 1 (node 89877) (node 89884))
  (join 10 4 (join 6 4 (join 2 1 (node 89883) (node 89882))
    (join 4 3 (field 0 12) (tap_expr 3 triple)))
   (join 4 2 (join 2 1 (node 89881) (node 89880)) (join 2 1 (node 89893) (node 58447)))).
Definition mask2 := join 2 1 (node 89879) (node 89879).
Definition mask4 := join 4 2 mask2 mask2.
Definition mask12 := join 12 8 mask4 (join 8 4 mask4 mask4).
Definition pair x y := parts (Z.b2z x) (Z.b2z y) 1 1.
Definition candidates k p ill irq :=
  parts (pair (k =? 10) (k =? 13))
    (parts (parts (pair (k =? 12) (k =? 7)) (parts (Z.b2z ill) p 1 3) 2 4)
      (parts (pair (k =? 15) (k =? 14)) (pair (k =? 9) irq) 2 2) 6 4) 2 10.
Definition sz x := Build_SZ x 12 false.
Definition clip x := zof (szBAnd (sz x) (sz 4095)).
Definition masked x y := clip (zof (szBAnd (sz x) (sz y))).
Definition first x := masked x (clip (zof (szBAdd (sz (clip (4095-clip x))) (sz 1)))).
Definition select k p ill irq (flush:bool) :=
  first (masked (candidates k p ill irq) (if flush then 4095 else 0)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma kind_eq a n v :
  row_at cells 218 n = Some (eqn a (test (tap_expr 5 (row 0 0)) (RV.lit 5 v))) ->
  0<=v<32 -> B a (kind st 0 =? v).
Proof.
  intros T N. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (good_tap d st H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [U V].
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
  change (value 1 (Z.land ((Z.b2z (pick st 5 (row 0 0) mod 2^5 =? v mod 32) mod 2) mod 2) 1) =
    value 1 (Z.b2z (pick st 5 (row 0 0) =? v))).
  rewrite (Z.mod_small _ _ U),(Z.mod_small _ _ N). destruct (_ =? _);reflexivity.
Qed.
Lemma requests :
  E req = value 12 (candidates (kind st 0) (pages st) (on st 0 12) (CsrIrq.taken st)).
Proof.
  pose proof (kind_eq 89877 289 10 ltac:(vm_compute;reflexivity) ltac:(lia)) as X10.
  pose proof (kind_eq 89884 294 13 ltac:(vm_compute;reflexivity) ltac:(lia)) as X13.
  pose proof (kind_eq 89883 293 12 ltac:(vm_compute;reflexivity) ltac:(lia)) as X12.
  pose proof (kind_eq 89882 292 7 ltac:(vm_compute;reflexivity) ltac:(lia)) as X7.
  pose proof (kind_eq 89881 291 15 ltac:(vm_compute;reflexivity) ltac:(lia)) as X15.
  pose proof (kind_eq 89880 290 14 ltac:(vm_compute;reflexivity) ltac:(lia)) as X14.
  pose proof (kind_eq 89893 296 9 ltac:(vm_compute;reflexivity) ltac:(lia)) as X9.
  pose proof (proj1 (CsrIrq.actual d st H)) as X0.
  pose proof (field_at _ _ H 0 12 ltac:(lia) ltac:(lia)) as Ill.
  pose proof (proj2 (good_tap d st H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as Pg.
  unfold req,candidates,pair,pages.
  refine (join_value d st 2 10 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
  - exact (join_value d st 1 1 (node 89877) (node 89884) _ _ ltac:(lia) ltac:(lia) X10 X13).
  - refine (join_value d st 6 4 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
    + refine (join_value d st 2 4 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
      * exact (join_value d st 1 1 (node 89883) (node 89882) _ _ ltac:(lia) ltac:(lia) X12 X7).
      * exact (join_value d st 1 3 _ _ _ _ ltac:(lia) ltac:(lia) Ill Pg).
    + refine (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) _ _).
      * exact (join_value d st 1 1 (node 89881) (node 89880) _ _ ltac:(lia) ltac:(lia) X15 X14).
      * exact (join_value d st 1 1 (node 89893) (node 58447) _ _ ltac:(lia) ltac:(lia) X9 X0).
Qed.
Lemma mask_value : E mask12 = value 12 (if flag st 89879 then 4095 else 0).
Proof.
  pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X.
  unfold mask12,mask4,mask2,ev,join,node,RV.cast. cbn [evalExpr].
  unfold PhysicalGuard.read in X. rewrite X. destruct (flag st 89879);reflexivity.
Qed.
Lemma both12 a b x y : E a = value 12 x -> E b = value 12 y ->
  E (RV.resize 12 (VExprBinOp VBinBAnd a b)) = value 12 (masked x y).
Proof.
  intros A B0. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite A,B0. reflexivity.
Qed.
Lemma invert12 a x : E a = value 12 x ->
  E (RV.resize 12 (VExprUniOp VUniNeg (RV.resize 12 a))) = value 12 (clip (4095-clip x)).
Proof.
  intro A. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite A. reflexivity.
Qed.
Lemma inc12 a x : E a = value 12 x ->
  E (RV.resize 12 (VExprBinOp VBinAdd a (RV.lit 12 1))) =
    value 12 (clip (zof (szBAdd (sz x) (sz 1)))).
Proof.
  intro A. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite A. reflexivity.
Qed.
Lemma extract12 x y : value 12 x = value 12 y -> y=x. Proof. intro F. now inversion F. Qed.
Lemma encoded :
  word st 89888 = select (kind st 0) (pages st) (on st 0 12) (CsrIrq.taken st) (flag st 89879).
Proof.
  set (x := masked (candidates (kind st 0) (pages st) (on st 0 12) (CsrIrq.taken st))
    (if flag st 89879 then 4095 else 0)).
  assert (X : rd d st 89889 = value 12 x).
  { apply (compute _ _ H 89889 12 288 71 (VExprBinOp VBinBAnd req mask12) _ ltac:(vm_compute;reflexivity)).
    exact (both12 _ _ _ _ requests mask_value). }
  assert (Y : rd d st 89886 = value 12 (clip (4095-clip x))).
  { apply (compute _ _ H 89886 12 295 75 (VExprUniOp VUniNeg (RV.resize 12 (node 89889))) _ ltac:(vm_compute;reflexivity)).
    exact (invert12 (node 89889) _ X). }
  assert (Z : rd d st 89887 = value 12 (clip (zof (szBAdd (sz (clip (4095-clip x))) (sz 1))))).
  { apply (compute _ _ H 89887 12 296 377 (VExprBinOp VBinAdd (node 89886) (RV.lit 12 1)) _ ltac:(vm_compute;reflexivity)).
    exact (inc12 (node 89886) _ Y). }
  pose proof (proj2 (PhysicalPc.get _ _ H 89888 12 297 954 ltac:(vm_compute;auto))) as F.
  assert (V : rd d st 89888 = value 12 (first x)).
  { apply (compute _ _ H 89888 12 297 954 (VExprBinOp VBinBAnd (node 89889) (node 89887)) _ ltac:(vm_compute;reflexivity)).
    exact (both12 (node 89889) (node 89887) _ _ X Z). }
  rewrite V in F. exact (extract12 _ _ F).
Qed.
End Run.
End TrapPriority.
