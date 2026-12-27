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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScGrow HumaDutNpcDeepLdRotate HumaDutExLoadMaskCore.
Module NpcDeepLdCuts.
Import ReadZero ExLoadBits StqFastTypeScGrow.
Definition zero st i l := atwidth l 64 /\ Z.testbit (word st (id l)) i=false.
Definition piece d st i e := exists x, good d st 64 e x /\ Z.testbit x i=false.
Definition rot st := (-NpcDeepLdRotate.head st) mod 64.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma back : rd d st 157536=value 6 (rot st).
Proof.
 apply (compute _ _ H 157536 6 14 102 (VExprUniOp VUniMinus (node 247229)) _
    ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
 pose proof (proj2 (PhysicalPc.get _ _ H 247229 6 856 719 ltac:(vm_compute;auto))) as E.
 unfold rd in E. rewrite E.
 change (value 6 (Z.land (((-NpcDeepLdRotate.head st) mod 2^6) mod 2^6) (Z.ones 6)) = value 6 (rot st)).
 rewrite Z.land_ones,!Zmod_mod by lia. reflexivity.
Qed.
Lemma undo i : 0<=i<64 ->
 Z.testbit (word st 157138) ((i+rot st) mod 64)=Z.testbit (ArbBus.val st NpcDeepLdRotate.bank) i.
Proof.
 intro I. rewrite (NpcDeepLdRotate.rotate _ _ H _ ltac:(apply Z.mod_pos_bound;lia)).
 unfold rot. rewrite Z.add_mod_idemp_l by lia.
 rewrite <- Z.add_mod_idemp_l by lia.
 rewrite Z.add_mod_idemp_r,Z.add_mod_idemp_l by lia.
 replace (i+ -NpcDeepLdRotate.head st+NpcDeepLdRotate.head st) with i by lia.
 now rewrite Z.mod_small by lia.
Qed.
Variables i:Z.
Hypothesis I:0<=i<64.
Lemma mask l e r : drives l 64 (both e (op r)) -> atwidth r 64 ->
 piece d st i e -> zero st i l.
Proof.
 intros D R (x&E&A). split;[exact (width_of _ _ _ D)|].
 pose proof (drive _ _ H _ 64 _ _ ltac:(lia) D
   (conjunction _ _ _ _ _ _ _ (from_good _ _ _ _ _ E)
    (from_good d st 64 (op r) _ (PhysicalPc.get _ _ H _ _ _ _ R))) i I) as X.
 unfold test in X. rewrite A in X. exact X.
Qed.
Lemma lowzero l : atwidth l 128 -> Z.testbit (word st (id l)) i=false ->
 piece d st i (low l 128 64).
Proof.
 intros W A. exists (word st (id l) mod 2^64). split.
 - exact (least _ _ H _ 128 64 W ltac:(lia) ltac:(lia)).
 - now rewrite Z.mod_pow2_bits_low by lia.
Qed.
Lemma left l : zero st i l -> piece d st i (op l).
Proof. intros [W A]. exact (ex_intro _ _ (conj (PhysicalPc.get _ _ H _ _ _ _ W) A)). Qed.
Lemma empty : piece d st i (RV.lit 64 0).
Proof. exists 0. split;[split;[lia|reflexivity]|apply Z.bits_0]. Qed.
Lemma combine l u v : drives l 64 (either u v) ->
 piece d st i u -> piece d st i v -> zero st i l.
Proof.
 intros D (x&E&A) (y&F&B). split;[exact (width_of _ _ _ D)|].
 pose proof (drive _ _ H _ 64 _ _ ltac:(lia) D
   (disjunction _ _ _ _ _ _ _ (from_good _ _ _ _ _ E) (from_good _ _ _ _ _ F)) i I) as X.
 unfold test in X. rewrite A,B in X. exact X.
Qed.
Lemma choice l g u v : drives l 64 (VExprCond (op g) u v) -> atwidth g 1 ->
 piece d st i u -> piece d st i v -> zero st i l.
Proof.
 intros D G (x&E&A) (y&F&B). split;[exact (width_of _ _ _ D)|].
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) (tap_bit _ _ H _ _ _ G) E F) as X.
 rewrite (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D) (proj2 X)).
 destruct (flag st (id g));assumption.
Qed.
Lemma shifted l y : drives l 128 (VExprBinOp VBinShr (join 128 64 (op y) (op y)) (node 157536)) ->
 zero st ((i+rot st) mod 64) y -> piece d st i (low l 128 64).
Proof.
 intros D [W B]. apply lowzero;[exact (width_of _ _ _ D)|].
 assert (X:good d st 64 (op y) (word st (id y))) by exact (PhysicalPc.get _ _ H _ _ _ _ W).
 destruct (LoadAddress.combine d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) X X) as [P E].
 set (v:=word st (id y)) in *. set (p:=parts v v 64 64) in *.
 change (0<=p<2^128) in P.
 change (ev d st (join 128 64 (op y) (op y))=value 128 p) in E.
 assert (R:0<=rot st<64) by (apply Z.mod_pos_bound;lia).
 assert (A:rd d st (id l)=value 128 (Z.shiftr p (rot st) mod 2^128)).
 { apply (compute d st H _ _ _ _ _ _ D).
   apply ExLoadMask.truncate;[lia|]. unfold ev. cbn [evalExpr]. unfold ev in E. rewrite E.
   unfold node. cbn [evalExpr]. pose proof back as K. unfold rd in K. rewrite K.
   change (value 128 (Z.shiftr (p mod 2^128) (rot st mod 64))=value 128 (Z.shiftr p (rot st))).
   now rewrite (Z.mod_small _ _ P),(Z.mod_small _ _ R). }
 rewrite (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D) A).
 rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
 unfold p. now rewrite NpcDeepLdRotate.twice by lia.
Qed.
End Circuit.
End NpcDeepLdCuts.
