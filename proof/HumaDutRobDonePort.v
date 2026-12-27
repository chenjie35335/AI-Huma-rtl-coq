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
From Huma Require Import HumaDutRobDoneCursor.
Module RobPort.
Import RobCursor.
Definition bank h (i:nat) := Z.to_nat ((h+Z.of_nat i) mod 8).
Definition line h (b:nat) := Z.to_nat ((h/8 + (if Z.of_nat b <? h mod 8 then 1 else 0)) mod 16).
Definition address h (i:nat) := Z.to_nat ((h+Z.of_nat i) mod 128).
Definition control b := nth b [57666;57700;57733;57767;57801;57835;57868;57902] 0.
Definition advance b := Tap 260319 8 (Some (Z.of_nat b)) 865 1260.
Definition lo := Tap 260314 16 (Some 0) 865 1255.
Definition hi := Tap 260314 16 (Some 15) 865 1255.
Definition rotated := join 16 1 (tap_expr 15 lo) (tap_expr 1 hi).
Definition source b := VExprCond (tap_expr 1 (advance b)) rotated (node 260314).
Definition position b := proper 1 (advance b) /\
  row_at cells 8 (997+b) = Some (assignment (control b) 16 (source b)) /\
  located 8 (997+b) (control b) 16.
Lemma positioned b : (b<8)%nat -> position b.
Proof. intro I. do 8 (destruct b;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition raw (b:nat) upper mask :=
  let i := Z.of_nat b in
  if bitSlice mask i (i+1) mod 2 =? 0 then upper
  else parts (bitSlice upper 0 15) (bitSlice upper 15 16) 15 1.
Definition sample h b := raw b (2^(h/8)) (2^(h mod 8)-1).
Definition each n p := forallb p (seq 0 n).
Lemma each_apply n p : each n p = true -> forall k, (k<n)%nat -> p k = true.
Proof.
  intros X k L. exact (proj1 (forallb_forall _ _) X k (proj2 (in_seq n 0 k) ltac:(lia))).
Qed.
Lemma checked : each 128 (fun u => each 8 (fun b =>
  let h := Z.of_nat u in ((sample h b =? 2^Z.of_nat (line h b)) &&
  (0 <=? sample h b) && (sample h b <? 65536)))) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma bound h b : 0<=h<128 -> (b<8)%nat ->
  0<=sample h b<2^16 /\ sample h b = 2^Z.of_nat (line h b).
Proof.
  intros H B.
  pose proof (each_apply _ _ (each_apply _ _ checked (Z.to_nat h) ltac:(lia)) b B) as X.
  cbv zeta in X. rewrite Z2Nat.id in X by lia.
  rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,Z.eqb_eq in X. tauto.
Qed.
Lemma selected d st b : observed d st -> valid st -> (b<8)%nat ->
  word st (control b) = 2^Z.of_nat (line (head st) b).
Proof.
  intros H [L [_ [Y Z]]] B. destruct (positioned b B) as [P [T N]].
  destruct (bound _ _ L B) as [M E]. rewrite <- E. unfold word at 1.
  rewrite <- (proj1 (typed _ _ H _ _ _ _ N)).
  refine (f_equal (fun r => match r with Sret v => zof (hbits v) | _ => 0 end)
    (compute _ _ H _ _ _ _ _ _ T _)).
  apply resize_same; [lia|exact M|].
  pose proof (proj2 (good_tap d st H 1 (advance b) ltac:(lia) P)) as A.
  pose proof (proj2 (good_tap d st H 16 (Tap 260314 16 None 865 1255) ltac:(lia)
    ltac:(vm_compute;auto))) as D.
  pose proof (join_value d st 15 1 _ _ _ _ ltac:(lia) ltac:(lia)
    (proj2 (good_tap d st H 15 lo ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
    (proj2 (good_tap d st H 1 hi ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as C.
  change (ev d st rotated = value 16 (parts (pick st 15 lo) (pick st 1 hi) 15 1)) in C.
  change (ev d st (node 260314) = value 16 (word st 260314)) in D.
  unfold ev,source. cbn [evalExpr]. unfold ev in A,C,D. rewrite A,D,C.
  unfold sample. rewrite <- Y,<- Z. unfold raw.
  change (Sret (if bitSlice (word st 260319) (Z.of_nat b) (Z.of_nat b+1) mod 2 =? 0
    then bits 16 (word st 260314) else bits 16 (parts (bitSlice (word st 260314) 0 15)
    (bitSlice (word st 260314) 15 16) 15 1)) = value 16 (raw b (word st 260314) (word st 260319))).
  unfold raw.
  destruct (bitSlice _ _ _ mod 2 =? 0);reflexivity.
Qed.
Lemma line_exact d st b l : observed d st -> valid st -> (b<8)%nat ->
  Z.testbit (word st (control b)) (Z.of_nat l) = Nat.eqb l (line (head st) b).
Proof.
  intros H V B. rewrite (selected _ _ _ H V B).
  destruct (Nat.eqb l (line (head st) b)) eqn:A.
  - apply Nat.eqb_eq in A. rewrite A. apply Z.pow2_bits_true. lia.
  - apply Nat.eqb_neq in A. apply Z.pow2_bits_false;lia.
Qed.
Lemma col_check : each 128 (fun u => each 8 (fun i => each 8 (fun b =>
  let h := Z.of_nat u in Bool.eqb
    (Z.testbit (2^(h mod 8)) (Z.of_nat ((b+8-i) mod 8)))
    (Nat.eqb b (bank h i))))) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma col_exact st i b : valid st -> (i<8)%nat -> (b<8)%nat ->
  Z.testbit (word st 260313) (Z.of_nat ((b+8-i) mod 8)) = Nat.eqb b (bank (head st) i).
Proof.
  intros [L [X _]] I B. rewrite X.
  pose proof (each_apply _ _ (each_apply _ _ (each_apply _ _ col_check
    (Z.to_nat (head st)) ltac:(lia)) i I) b B) as E.
  cbv zeta in E. rewrite Z2Nat.id in E by lia. exact (proj1 (Bool.eqb_true_iff _ _) E).
Qed.
Lemma address_check : each 128 (fun u => each 8 (fun i =>
  let h := Z.of_nat u in let a := address h i in let b := bank h i in
    Nat.eqb (a mod 8) b && Nat.eqb (a / 8) (line h b))) = true.
Proof. vm_compute;reflexivity. Qed.
Theorem coordinates st i : valid st -> (i<8)%nat ->
  let h := head st in let a := address h i in let b := bank h i in
  (a < 128)%nat /\ (b < 8)%nat /\ (line h b < 16)%nat /\
  (a mod 8)%nat = b /\ (a / 8)%nat = line h b.
Proof.
  intros [L _] I h a b.
  pose proof (each_apply _ _ (each_apply _ _ address_check (Z.to_nat h) ltac:(unfold h;lia)) i I) as E.
  cbv zeta in E. rewrite Z2Nat.id in E by (unfold h;lia).
  rewrite andb_true_iff,!Nat.eqb_eq in E. fold b a in E.
  assert (A:(a<128)%nat).
  { unfold a,address. pose proof (Z.mod_pos_bound (h+Z.of_nat i) 128 ltac:(lia)). lia. }
  destruct E as [B C]. repeat split; try assumption.
  - rewrite <- B. apply Nat.mod_upper_bound. lia.
  - rewrite <- C. apply Nat.div_lt_upper_bound;lia.
Qed.
End RobPort.
