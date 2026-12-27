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
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
Module LdClass.
Definition opcode := tap_expr 7 (Tap 209152 32 (Some 0) 197 62).
Definition short := join 32 7 (RV.lit 25 0) opcode.
Definition sfence := join 32 25 (tap_expr 7 (Tap 209152 32 (Some 25) 197 62))
  (join 25 15 (RV.lit 10 0) (tap_expr 15 (Tap 209152 32 (Some 0) 197 62))).
Lemma low a b w n : 7 <= n -> parts a b w n mod 128 = b mod 128.
Proof.
  intro N. unfold parts.
  change (Z.lor (Z.shiftl (a mod 2^w) n) (b mod 2^n) mod 2^7 = b mod 2^7).
  rewrite <- Z.land_ones, Z.land_lor_distr_l, !Z.land_ones, Z.shiftl_mul_pow2 by lia.
  assert (D : (2^7 | 2^n)).
  { exists (2^(n-7)). rewrite <- Z.pow_add_r by lia. f_equal;lia. }
  rewrite Z.mod_mod_divide by exact D.
  rewrite (proj2 (Z.mod_divide ((a mod 2^w) * 2^n) (2^7) ltac:(lia))) by (apply Z.divide_mul_r; exact D).
  rewrite Z.lor_0_l.
  reflexivity.
Qed.
Lemma low_slice x n : 7 <= n -> bitSlice x 0 n mod 128 = x mod 128.
Proof.
  intro N. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.sub_0_r, Z.pow_0_r, Z.div_1_r.
  apply Z.mod_mod_divide. exists (2^(n-7)). change (2^n = 2^(n-7)*2^7).
  rewrite <- Z.pow_add_r by lia. f_equal;lia.
Qed.
Definition memory st := LoadDecode.load st = true \/ LoadDecode.store st = true.
Definition opcode_ok x := x mod 128 = 3 \/ x mod 128 = 35.
Lemma memory_opcode st :
  memory st -> opcode_ok (word st 209152).
Proof.
  intro L. unfold memory,LoadDecode.load, LoadDecode.store, hit in L. unfold opcode_ok.
  assert (K : opcode_ok (decode st mod 2^32)).
  { rewrite !orb_true_iff in L.
    destruct L as [[A|[A|[A|[A|A]]]]|[A|[A|A]]];apply Z.eqb_eq in A; rewrite <- A; [left|left|left|left|left|right|right|right];reflexivity. }
  unfold opcode_ok in K. rewrite !Z.mod_mod_divide in K by (exists 33554432;reflexivity).
  unfold decode in K. rewrite !low, low_slice in K by lia. exact K.
Qed.
Section Decode.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis L : memory st.
Local Notation B := (PhysicalGuard.read d st).
Lemma false_hit k p n c e x :
  row_at cells p n = Some (eqn k (test (RV.lit 32 c) e)) ->
  ev d st e = value 32 x ->
  opcode_ok x -> 0 <= c < 2^32 -> ~opcode_ok c ->
  B k false.
Proof.
  intros T A X C D.
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (x mod 2^32))))) =
          value 1 0).
  rewrite (Z.mod_small _ _ C), (proj2 (Z.eqb_neq _ _)).
  - reflexivity.
  - intros ->. apply D. unfold opcode_ok. rewrite !Z.mod_mod_divide by (exists 33554432;reflexivity). exact X.
Qed.
Lemma code_miss k p n c :
  row_at cells p n = Some (eqn k (test (RV.lit 32 c) code_expr)) ->
  0 <= c < 2^32 -> ~opcode_ok c -> B k false.
Proof.
  intro T. apply (false_hit _ _ _ _ _ _ T (LoadLogic.decoded _ _ H)).
  unfold opcode_ok, decode. rewrite !low, low_slice by lia. exact (memory_opcode _ L).
Qed.
Lemma full_miss k p n c :
  row_at cells p n = Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
  0 <= c < 2^32 -> ~opcode_ok c -> B k false.
Proof.
  intro T. apply (false_hit _ _ _ _ _ _ T (proj2 (get _ _ H 209152 32 197 62
    ltac:(vm_compute;auto))) (memory_opcode _ L)).
Qed.
Lemma jal : B 211242 false.
Proof.
  pose proof (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 0) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate))) as A.
  pose proof (join_value d st 25 7 (RV.lit 25 0) opcode 0 _ ltac:(lia) ltac:(lia) eq_refl A) as J.
  apply (false_hit 211242 198 159 111 short _ ltac:(vm_compute;reflexivity) J);
   [unfold opcode_ok;cbn [pick key offset];rewrite low,low_slice by lia;exact (memory_opcode _ L)|lia|intros [B1|B1];discriminate].
Qed.
Lemma sfence_miss : B 209449 false.
Proof.
  pose proof (proj2 (good_tap _ _ H 7 (Tap 209152 32 (Some 25) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate))) as U.
  pose proof (proj2 (good_tap _ _ H 15 (Tap 209152 32 (Some 0) 197 62) ltac:(lia)
    ltac:(vm_compute; repeat constructor;discriminate))) as D.
  pose proof (join_value d st 10 15 (RV.lit 10 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl D) as M.
  pose proof (join_value d st 7 25 _ _ _ _ ltac:(lia) ltac:(lia) U M) as J.
  apply (false_hit 209449 198 117 301990003 sfence _ ltac:(vm_compute;reflexivity) J);
   [unfold opcode_ok;cbn [pick key offset];rewrite !low,low_slice by lia;exact (memory_opcode _ L)|lia|intros [B1|B1];discriminate].
Qed.
End Decode.
End LdClass.
