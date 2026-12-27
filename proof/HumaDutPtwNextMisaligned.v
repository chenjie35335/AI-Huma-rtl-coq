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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require HumaPtw.
Module PtwMisaligned.
Definition indices := [19;18;17;16;15;14;13;12;11;10].
Definition any x l xs := existsb (fun i=>l && Z.testbit x i) xs.
Lemma field x i : 0<=i<10 ->
  Z.testbit (bitSlice x 10 20) i=Z.testbit x (i+10).
Proof.
  intros I. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.mod_pow2_bits_low, <-Z.shiftr_div_pow2, Z.shiftr_spec by lia. reflexivity.
Qed.
Lemma mismatch x l : any x l indices = HumaPtw.mismatch x l.
Proof.
  unfold any,HumaPtw.mismatch. destruct l;[|reflexivity].
  cbn [andb]. apply eq_true_iff_eq. rewrite existsb_exists, negb_true_iff,Z.eqb_neq.
  split.
  - intros (i & I & T) Z0.
    assert (J:10<=i<20) by (unfold indices in I;cbn in I;lia).
    pose proof (field x (i-10) ltac:(lia)) as K.
    replace (i-10+10) with i in K by lia. rewrite Z0,Z.bits_0,T in K. discriminate.
  - intro N. destruct (existsb (fun i=>Z.testbit x i) indices) eqn:E.
    + apply existsb_exists in E. exact E.
    + exfalso. apply N. apply Z.bits_inj'. intros i I. rewrite Z.bits_0.
      destruct (Z_lt_ge_dec i 10).
      * rewrite field by lia. destruct (Z.testbit x (i+10)) eqn:T;[|reflexivity].
        assert (K:existsb (fun i=>Z.testbit x i) indices=true).
        { apply existsb_exists. exists (i+10). split;[unfold indices;cbn;lia|exact T]. }
        congruence.
      * rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pow2_bits_high;lia.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E a b := (ev d st a = value 1 (Z.b2z b)).
Lemma valid : B 177497 (top st).
Proof.
  apply (compute _ _ H 177497 1 811 426
    (VExprBinOp VBinLe (sign (RV.num 1)) (sign (join 32 1 (RV.lit 31 0) (node 177481)))) _
    ltac:(vm_compute;reflexivity)).
  pose proof (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto)) as A.
  unfold ev,sign,join,RV.resize,RV.cast,node,top. cbn [evalExpr]. unfold PhysicalGuard.read in A.
  rewrite A. destruct (flag st 177481);reflexivity.
Qed.
Lemma next k p n a m i t xs :
  row_at cells 812 m = Some (assignment a 1 (VExprBinOp VBinLAnd (node 177497) (PtwNext.field i))) ->
  row_at cells p n = Some (assignment k 1 (VExprCond (node a) (RV.lit 1 1) t)) ->
  0<=i<32 -> E t (any (raw st) (top st) xs) ->
  B k (any (raw st) (top st) (i::xs)).
Proof.
  intros A K I T. pose proof (land _ _ H _ _ _ _ _ _ _ A valid (read_field _ _ H _ I)) as R.
  pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ true _ K R
    ltac:(split;[cbn;lia|reflexivity]) (conj (HumaPtw.flag_bounds _) T)) as V.
  exact V.
Qed.
Lemma alignment : flag st 328476=HumaPtw.mismatch (raw st) (top st).
Proof.
  rewrite <-mismatch. apply (ReadRoute.bit_value d st 328476).
  unfold indices.
  refine (next _ 817 217 177498 399 19 (node 328477) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 817 125 177496 398 18 (node 328478) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 817 33 177495 397 17 (node 328479) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 816 813 177494 396 16 (node 328480) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 816 580 177493 395 15 (node 328481) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 816 219 177492 394 14 (node 328482) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 815 634 177491 393 13 (node 328483) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 815 336 177490 392 12 (node 328484) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 814 194 177489 391 11 (node 328485) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  refine (next _ 812 700 177488 390 10 (RV.lit 1 0) _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) _).
  reflexivity.
Qed.
End Logic.
End PtwMisaligned.
