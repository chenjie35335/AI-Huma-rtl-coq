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
Module PtwOwner.
Definition inv := VExprUniOp VUniNeg (RV.resize 2 (join 2 1 (RV.lit 1 0) (node 177462))).
Definition bound := VExprBinOp VBinGe (sign (node 177466)) (sign (RV.lit 2 2)).
Definition high := VExprPriSelectConstRange (node 177466) (RV.num 1) (RV.num 1).
Definition shr e := VExprBinOp VBinShr e (VExprBinOp VBinMul (low 177466 1) (RV.num 20)).
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Lemma selector :
  E (low 177466 1) = value 1 (1-Z.b2z (owner_i st)) /\
  E high = value 1 1 /\ R 177467 = value 1 1.
Proof.
  pose proof (tap_bit _ _ H 177462 807 397 ltac:(vm_compute;auto)) as S.
  unfold PhysicalGuard.read in S. fold (owner_i st) in S.
  assert (A : R 177466 = value 2 (3-Z.b2z (owner_i st))).
  { apply (compute _ _ H 177466 2 807 426 inv _ ltac:(vm_compute; reflexivity)).
    unfold ev,inv,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite S. destruct (owner_i st);reflexivity. }
  unfold rd in A.
  split; [|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite A. destruct (owner_i st);reflexivity.
  - unfold ev,high,node. cbn [evalExpr]. rewrite A. destruct (owner_i st);reflexivity.
  - apply (compute _ _ H 177467 1 808 70 bound _ ltac:(vm_compute; reflexivity)).
    unfold ev,bound,sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite A. destruct (owner_i st);reflexivity.
Qed.
Lemma shift e i z :
  0 <= i < 2 -> E (low 177466 1) = value 1 (1-i) -> E e = value 40 z ->
  E (RV.resize 20 (shr e)) =
    value 20 ((Z.shiftr (z mod 2^40) ((1-i)*20)) mod 2^20).
Proof.
  intros I A B. unfold ev,RV.resize,RV.cast,shr in *. cbn [evalExpr sfbits].
  rewrite A,B.
  change (Sret (HMapBits (szBAnd
    (Build_SZ ((Z.shiftr (z mod 2^40) ((((1-i) mod 2^1) * (20 mod 2^32)) mod 2^32)) mod 2^20) 20 false)
    (Build_SZ (2^20-1) 20 false))) = value 20 ((Z.shiftr (z mod 2^40) ((1-i)*20)) mod 2^20)).
  rewrite (Z.mod_small (1-i) (2^1) ltac:(lia)),(Z.mod_small 20 (2^32) ltac:(lia)),
    (Z.mod_small ((1-i)*20) (2^32) ltac:(lia)).
  rewrite mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma select e xs i v :
  (i < 2)%nat -> E (low 177466 1) = value 1 (1-Z.of_nat i) ->
  Pack.packed d st 20 40 e xs -> nth_error xs i = Some v ->
  E (RV.resize 20 (shr e)) = value 20 v.
Proof.
  intros I A (_ & _ & z & B & P) T. destruct (P _ _ T) as [V G].
  rewrite (shift e (Z.of_nat i) z ltac:(lia) A B).
  f_equal. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 20) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia.
    destruct (Z_lt_ge_dec j 0) as [J|J].
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite Z.shiftr_spec, Z.mod_pow2_bits_low by nia.
      rewrite <- (G j ltac:(lia)). f_equal. nia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ V) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.

Lemma choose e f x y k m b l g p n q j r t :
  good d st 20 e x -> good d st 20 f y ->
  row_at cells p n = Some (assignment k 20 (shr (join 40 20 e f))) ->
  row_at cells q j = Some (assignment m 20 (VExprCond (node 177467) (node k) (node l))) ->
  row_at cells r t = Some (assignment b 20 (VExprCond high (node m) (node g))) ->
  (exists u, R l = Sret u) -> (exists u, R g = Sret u) ->
  word st b = if owner_i st then y else x.
Proof.
  intros [X A] [Y B] K M W L G.
  pose proof (Pack.branch d st 20 20 e f [x] [y] ltac:(lia)
    (Pack.leaf d st 20 _ _ ltac:(lia) X A) (Pack.leaf d st 20 _ _ ltac:(lia) Y B)) as Tree.
  destruct selector as [Lo [Hi V]].
  set (i:=if owner_i st then 1%nat else 0%nat).
  set (z:=if owner_i st then y else x).
  assert (T:E (RV.resize 20 (shr (join 40 20 e f))) = value 20 z).
  { refine (select _ _ i z _ _ Tree _); unfold i,z; destruct (owner_i st);try lia;auto. }
  assert (Z0:0<=z<2^20) by (unfold z; destruct (owner_i st);assumption).
  pose proof (compute _ _ H _ _ _ _ _ _ K T) as S.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) Z0 V S L) as D.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ W ltac:(lia) Z0 Hi D G) as F.
  rewrite (read_eq _ _ b (proj1 (lookup _ _ H _ _ _ W))) in F.
  unfold word. rewrite F. reflexivity.
Qed.
Lemma addresses :
  vpn st = (if owner_i st then word st 177431 else word st 177412) /\
  root st = (if owner_i st then word st 177432 else word st 177413).
Proof.
  split.
  - exact (choose (node 177412) (node 177431) _ _ 177463 177464 177465 364254 364255 808 69 808 229 808 519
      (PhysicalPc.get _ _ H 177412 20 807 403 ltac:(vm_compute;auto))
      (PhysicalPc.get _ _ H 177431 20 400 31 ltac:(vm_compute;auto))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      (U 364254 0%nat 1868%nat ltac:(vm_compute;reflexivity)) (U 364255 0%nat 1869%nat ltac:(vm_compute;reflexivity))).
  - exact (choose (node 177413) (node 177432) _ _ 177468 177469 177470 364256 364257 808 71 808 230 808 520
      (PhysicalPc.get _ _ H 177413 20 807 404 ltac:(vm_compute;auto))
      (PhysicalPc.get _ _ H 177432 20 400 32 ltac:(vm_compute;auto))
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      (U 364256 0%nat 1870%nat ltac:(vm_compute;reflexivity)) (U 364257 0%nat 1871%nat ltac:(vm_compute;reflexivity))).
Qed.
End Run.
End PtwOwner.
