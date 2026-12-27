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
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
Module IrqBits.
Lemma singleton x i : 0<=i ->
  Z.land x (2^i) = if Z.testbit x i then 2^i else 0.
Proof.
  intro I. apply Z.bits_inj. intro j. rewrite Z.land_spec.
  destruct (Z.eq_dec i j) as [<-|N].
  - rewrite Z.pow2_bits_true by lia. destruct (Z.testbit x i);[rewrite Z.pow2_bits_true|rewrite Z.bits_0];auto.
  - rewrite Z.pow2_bits_false by lia. rewrite andb_false_r.
    destruct (Z.testbit x i);[rewrite Z.pow2_bits_false|rewrite Z.bits_0];auto.
Qed.
Definition piece a i := Z.b2z (Z.testbit a i).
Definition grp b := parts b 0 1 3.
Definition sshape w x := parts (parts 0 (grp (piece x 9)) (w-10) 4)
  (parts (grp (piece x 5)) (parts (piece x 1) 0 1 1) 4 2) (w-6) 6.
Definition mshape x := parts (grp (piece x 11)) (parts (grp (piece x 7)) (grp (piece x 3)) 4 4) 4 8.
Definition lshape x := parts 0 (parts (parts (parts (piece x 11) 0 1 1) (parts (piece x 9) 0 1 1) 2 2)
  (parts (grp (piece x 7)) (grp (piece x 3)) 4 4) 4 8) 20 12.
Lemma smask w x : w=12 \/ w=32 -> sshape w x = Z.land x 0x222.
Proof.
  intro W. change 0x222 with (Z.lor (2^9) (Z.lor (2^5) (2^1))).
  rewrite !Z.land_lor_distr_r,!singleton by lia.
  unfold sshape,piece. destruct W as [-> | ->]; destruct (Z.testbit x 9),(Z.testbit x 5),(Z.testbit x 1);reflexivity.
Qed.
Lemma mmask x : mshape x = Z.land x 0x888.
Proof.
  change 0x888 with (Z.lor (2^11) (Z.lor (2^7) (2^3))).
  rewrite !Z.land_lor_distr_r,!singleton by lia.
  unfold mshape,piece. destruct (Z.testbit x 11),(Z.testbit x 7),(Z.testbit x 3);reflexivity.
Qed.
Lemma lmask x : lshape x = Z.land x 0xa88.
Proof.
  change 0xa88 with (Z.lor (2^11) (Z.lor (2^9) (Z.lor (2^7) (2^3)))).
  rewrite !Z.land_lor_distr_r,!singleton by lia.
  unfold lshape,piece. destruct (Z.testbit x 11),(Z.testbit x 9),(Z.testbit x 7),(Z.testbit x 3);reflexivity.
Qed.
End IrqBits.
