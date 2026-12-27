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
From Huma Require Import HumaDutStqFastMask HumaDutStqFastStrobe.
Module StqFastShift.
Lemma normalize x :
 szBAnd (Build_SZ x 32 false) (Build_SZ (2^32-1) 32 false) = Build_SZ (x mod 2^32) 32 false.
Proof.
 rewrite <- (Pack.mask 32 (x mod 2^32) ltac:(lia) (Z.mod_pos_bound x (2^32) ltac:(lia))).
 unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
 now rewrite !Z.mod_mod by lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma zeros w e x : 0<w<32 ->
 ev d st e = value w (x mod 2^w) ->
 ev d st (join 32 w (RV.lit (32-w) 0) e) = value 32 (x mod 2^w).
Proof.
 intros W X.
 pose proof (LoadLogic.join_value d st (32-w) w (RV.lit (32-w) 0) e 0 _ ltac:(lia) ltac:(lia) eq_refl X) as F.
 unfold LoadLogic.parts in F. replace (32-w+w) with 32 in F by lia.
 rewrite Z.mod_0_l,Z.shiftl_0_l,Z.lor_0_l,Z.mod_mod in F by (apply Z.pow_nonzero;lia). exact F.
Qed.
Lemma shift_value t l w :
 valid t -> 0<w<32 ->
 Stq.drives l 32 (StqFastPins.shift 32
   (join 32 w (RV.lit (32-w) 0) (sl (entry t) 55 w))
   (join 5 3 (sl (entry t) 87 2) (RV.lit 3 0))) ->
 rd d st (id l) = value 32
   (Z.shiftl (Stq.data st t mod 2^w) (8*(addr st t mod 4)) mod 2^32).
Proof.
 intros V W D.
 pose proof (zeros _ _ _ W (StqFastStrobe.slice _ _ H _ 55 w V ltac:(lia) ltac:(lia) ltac:(lia))) as B.
 fold (Stq.data st t) in B.
 pose proof (StqFastStrobe.offset _ _ H _ V) as A.
 assert (R:0<=Stq.data st t mod 2^w<2^32).
 { pose proof (Z.mod_pos_bound (Stq.data st t) (2^w) ltac:(apply Z.pow_pos_nonneg;lia)).
   pose proof (Z.pow_lt_mono_r 2 w 32 ltac:(lia) ltac:(lia)). lia. }
 apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,StqFastPins.shift in *. cbn [evalExpr sfbits]. rewrite B.
 unfold join,RV.cast. cbn [evalExpr sfbits]. rewrite A.
 destruct (StqFastStrobe.pos st t) as [->|[->|[->| ->]]];
   match goal with |- _ = Sret (Frame.bits _ (Z.shiftl ?z ?n mod _)) =>
     change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftl (z mod 2^32) n) 32 false)
       (Build_SZ (2^32-1) 32 false))) = value 32 (Z.shiftl z n mod 2^32))
   end; rewrite (Z.mod_small _ _ R),normalize;reflexivity.
Qed.
End Circuit.
End StqFastShift.
