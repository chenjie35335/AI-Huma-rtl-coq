From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScGrow HumaDutNpcDeepLdRotate HumaDutExLoadMaskCore.
From Huma Require Import HumaDutNpcDeepLdCuts.
Module NpcDeepLdIqRpBits.
Import ReadZero ExLoadBits StqFastTypeScGrow NpcDeepLdCuts.
Definition bit_at st i l := Z.testbit (word st (id l)) i.
Definition sample d st i e b := exists x, good d st 64 e x /\ Z.testbit x i=b.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variables i:Z.
Hypothesis I:0<=i<64.
Lemma lowread l b : atwidth l 128 -> Z.testbit (word st (id l)) i=b ->
 sample d st i (low l 128 64) b.
Proof.
 intros W A. exists (word st (id l) mod 2^64). split.
 - exact (least _ _ H _ 128 64 W ltac:(lia) ltac:(lia)).
 - now rewrite Z.mod_pow2_bits_low by lia.
Qed.
Lemma left l : atwidth l 64 -> sample d st i (op l) (bit_at st i l).
Proof. intro W. exact (ex_intro _ _ (conj (PhysicalPc.get _ _ H _ _ _ _ W) eq_refl)). Qed.
Lemma empty : sample d st i (RV.lit 64 0) false.
Proof. exists 0. split;[split;[lia|reflexivity]|apply Z.bits_0]. Qed.
Lemma combine l u v a b : drives l 64 (either u v) ->
 sample d st i u a -> sample d st i v b -> bit_at st i l=(a||b).
Proof.
 intros D (x&E&A) (y&F&B). unfold bit_at.
 pose proof (drive _ _ H _ 64 _ _ ltac:(lia) D
   (disjunction _ _ _ _ _ _ _ (from_good _ _ _ _ _ E) (from_good _ _ _ _ _ F)) i I) as X.
 unfold test in X. rewrite A,B in X. exact X.
Qed.
Lemma choice l g u v a b : drives l 64 (VExprCond (op g) u v) -> atwidth g 1 ->
 sample d st i u a -> sample d st i v b -> bit_at st i l=(if flag st (id g) then a else b).
Proof.
 intros D G (x&E&A) (y&F&B). unfold bit_at.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) (tap_bit _ _ H _ _ _ G) E F) as X.
 rewrite (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D) (proj2 X)).
 destruct (flag st (id g));assumption.
Qed.
Lemma shifted l y : drives l 128 (VExprBinOp VBinShr (join 128 64 (op y) (op y)) (node 157536)) ->
 atwidth y 64 -> sample d st i (low l 128 64) (bit_at st ((i+rot st) mod 64) y).
Proof.
 intros D W. apply lowread;[exact (width_of _ _ _ D)|].
 assert (X:good d st 64 (op y) (word st (id y))) by exact (PhysicalPc.get _ _ H _ _ _ _ W).
 destruct (LoadAddress.combine d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) X X) as [P E].
 set (v:=word st (id y)) in *. set (p:=parts v v 64 64) in *.
 change (0<=p<2^128) in P.
 change (ev d st (join 128 64 (op y) (op y))=value 128 p) in E.
 assert (R:0<=rot st<64) by (apply Z.mod_pos_bound;lia).
 assert (A:rd d st (id l)=value 128 (Z.shiftr p (rot st) mod 2^128)).
 { apply (compute d st H _ _ _ _ _ _ D).
   apply ExLoadMask.truncate;[lia|]. unfold ev. cbn [evalExpr]. unfold ev in E. rewrite E.
   unfold node. cbn [evalExpr]. pose proof (NpcDeepLdCuts.back _ _ H) as K. unfold rd in K. rewrite K.
   change (value 128 (Z.shiftr (p mod 2^128) (rot st mod 64))=value 128 (Z.shiftr p (rot st))).
   now rewrite (Z.mod_small _ _ P),(Z.mod_small _ _ R). }
 rewrite (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D) A).
 rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
 unfold bit_at,p,v. now rewrite NpcDeepLdRotate.twice by lia.
Qed.
End Circuit.
End NpcDeepLdIqRpBits.
