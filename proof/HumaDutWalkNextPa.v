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
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext HumaDutArbBus HumaDutTvec.
Import WalkNext LoadLogic ArbBus.
Module WalkPa.
Definition va_id i := nth i [177204;177223;177239;177255;177275;177293;177312;177328] 0.
Definition low i := Tap (va_id i) 32 (Some 0) 251 (108+29*i).
Definition delta i := Cat (Zero 27) (Cat (Wire 3 (FetchLine.off i)) (Zero 2)).
Definition addr i := Cat (Wire 20 (it i 395)) (Wire 12 (low i)).
Definition cert i :=
  proper 32 (it i 415) /\ valid (delta i) /\ valid (addr i) /\
  row_at cells 251 (108+29*i) = Some (assignment (va_id i) 32
    (VExprBinOp VBinAdd (tap_expr 32 (it i 415)) (expr (delta i)))) /\
  row_at cells 846 (203+35*i) = Some
    (RV.Eqn (232169+35*Z.of_nat i) 32 true None (RV.resize 32 (expr (addr i)))).
Lemma table i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition base st i := bitSlice (fetch st i) 415 447.
Definition va st i := (base st i + pick st 3 (FetchLine.off i) * 4) mod 2^32.
Definition physical st i := parts (bitSlice (fetch st i) 395 415) (va st i) 20 12.
Lemma va_value d st i : observed d st -> cert i -> word st (va_id i) = va st i.
Proof.
  intros H (B & D & _ & V & _).
  destruct (good_tap _ _ H 32 _ ltac:(lia) B) as [X E].
  destruct (evaluate d st _ H D) as [Y F].
  assert (Off : 0<=pick st 3 (FetchLine.off i)<2^3).
  { exact (proj1 (good_tap d st H 3 (FetchLine.off i) ltac:(lia) (proj2 (proj1 (proj1 (proj2 D)))))). }
  assert (U : val st (delta i) = pick st 3 (FetchLine.off i)*4).
  { change (parts 0 (parts (pick st 3 (FetchLine.off i)) 0 3 2) 27 5 = pick st 3 (FetchLine.off i)*4).
    rewrite Tvec.shift by exact Off.
    unfold parts. change (Z.lor 0 ((pick st 3 (FetchLine.off i)*4) mod 32) = pick st 3 (FetchLine.off i)*4).
    rewrite Z.lor_0_l. apply Z.mod_small. lia. }
  assert (K : rd d st (va_id i) = value 32
      ((pick st 32 (it i 415)+val st (delta i)) mod 2^32)).
  { apply (compute _ _ H _ _ _ _ _ _ V).
    unfold ev,RV.resize,RV.cast in E,F |- *. cbn [evalExpr]. rewrite E,F.
    change (value 32 (Z.land (((pick st 32 (it i 415) mod 2^32 +
      val st (delta i) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) =
      value 32 ((pick st 32 (it i 415)+val st (delta i)) mod 2^32)).
    change (0 <= val st (delta i) < 2^32) in Y.
    rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity. }
  assert (L : located 251 (108+29*i) (va_id i) 32) by (unfold located;rewrite V;split;reflexivity).
  rewrite (proj1 (typed _ _ H _ _ _ _ L)), U in K. unfold word. rewrite K. reflexivity.
Qed.
Lemma sampled st i : (i<8)%nat -> source st i paa = word st (232169+35*Z.of_nat i).
Proof. do 8 (destruct i; [intro;reflexivity|]). lia. Qed.
Theorem previous_pa start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  source (fst (snapshots (S j))) i paa = physical (fst (snapshots j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (table i I) as C. destruct C as (_ & _ & A & _ & R).
  destruct (evaluate _ _ _ H A) as [B E].
  pose proof (U _ _ _ R eq_refl eq_refl _ (resize_same d _ 32 _ _ ltac:(lia) B E)) as K.
  rewrite sampled by exact I. cbn [RV.lhs] in K. unfold word at 1. rewrite K.
  set (st := fst (snapshots j)).
  change (parts (bitSlice (fetch st i) 395 415) (bitSlice (word st (va_id i)) 0 12) 20 12 = physical st i).
  fold st in H. rewrite (va_value _ _ _ H (table i I)).
  unfold physical,parts. rewrite (bitSlice_alt (va st i) 0 12) by lia.
  unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r,Z.sub_0_r,Z.mod_mod by lia. reflexivity.
Qed.
End WalkPa.
