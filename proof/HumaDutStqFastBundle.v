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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqFastPins.
Import StqFastPins.
Module StqFastBundle.
Definition idxs := [0;1;2;3;4;5;6;7]%nat.
Definition extract st k w i :=
 Z.shiftr (word st k) ((7-Z.of_nat i)*w) mod 2^w.
Definition lead (which:taps -> pin) w offset i :=
 let p:=which (pins i) in Tap (id p) w offset (pg p) (ix p).
Definition layout k n width items :=
 row_at outputs 2 n = Some (assignment k (8*width)
  (tree_of width (map (fun i => tap_expr width (items i)) idxs))).
Lemma m : layout 396295 18 32 (lead masked 32 None).
Proof. vm_compute;reflexivity. Qed.
Lemma s : layout 396294 17 5 (lead strobe 5 None).
Proof. vm_compute;reflexivity. Qed.
Lemma lo : layout 396297 20 4 (lead strobe 5 (Some 0)).
Proof. vm_compute;reflexivity. Qed.
Lemma a : layout 396292 15 32 (lead shifted 32 None).
Proof. vm_compute;reflexivity. Qed.
Lemma normalize w x : 0<w ->
 szBAnd (Build_SZ x w false) (Build_SZ (2^w-1) w false) = Build_SZ (x mod 2^w) w false.
Proof.
 intro W. rewrite <- (Pack.mask w (x mod 2^w) W
    (Z.mod_pos_bound x (2^w) ltac:(apply Z.pow_pos_nonneg;lia))).
 unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
 now rewrite !Z.mod_mod by (apply Z.pow_nonzero;lia).
Qed.
Lemma reads d st k n w items i :
 observed d st -> layout k n w items -> 0<w<=32 ->
 (forall h, (h<8)%nat -> proper w (items h)) -> (i<8)%nat ->
 extract st k w i = pick st w (items i).
Proof.
 intros H T W C I.
 assert (P:Forall2 (good d st w) (map (fun h=>tap_expr w (items h)) idxs)
     (map (fun h=>pick st w (items h)) idxs)).
 { do 8 (apply Forall2_cons;[apply (good_tap _ _ H w _ ltac:(lia));apply C;lia|]).
   constructor. }
 destruct (Select.tree_values d st w (map (fun h=>tap_expr w (items h)) idxs) _ W eq_refl P) as (_ & _ & z & B & D).
 assert (E:sfind k st = value (8*w) (z mod 2^(8*w))).
 { refine (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H)
    T eq_refl (output_decl _ _ H _ _ _ T) _).
   unfold NS.rhs,assignment,ev,RV.resize,RV.cast in *. cbn [RV.rhs evalExpr sfbits]. rewrite B.
   change (Sret (HMapBits (szBAnd (szCastV (Build_SZ (8*w) 32 false) (Build_SZ z (8*w) false))
      (Build_SZ (2^(8*w)-1) (8*w) false))) = value (8*w) (z mod 2^(8*w))).
   unfold szCastV. cbn [zof szof]. rewrite Z.eqb_refl,normalize by lia. reflexivity. }
 assert (Y:nth_error idxs i=Some i).
 { destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try reflexivity;lia. }
 destruct (D i (pick st w (items i)) ltac:(rewrite nth_error_map,Y;reflexivity)) as [V G].
 unfold extract,word. rewrite E. cbn [value bits hbits zof].
 apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j w) as [L|L].
 - rewrite Z.mod_pow2_bits_low by lia.
   destruct (Z_lt_ge_dec j 0) as [J|J].
   + now rewrite !Z.testbit_neg_r by lia.
   + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by nia.
     rewrite <- (G j ltac:(lia)). f_equal. nia.
 - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
   now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End StqFastBundle.
