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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutSelect
 HumaDutLoadCore HumaDutReadRoute HumaDutLoadHistory HumaDutMatchExtract
 HumaDutMatchDecodeBus HumaDutNpcNextChain.
Import Bus Frame NativeStore LoadLogic MatchDecodeBus.
Module PclenIdu.
(* 24 physical opcode comparators in idu_ctrl_decode. *)
Definition jal i := nth i [133187;135716;138234;140785;143307;145800;148293;150827] 0.
Definition jalr i := nth i [133196;135728;138245;140800;143309;145801;148305;150835] 0.
Definition br i := nth i [133205;135738;138258;140818;143316;145802;148323;150841] 0.
Definition op i := Tap (queue_key i) 43 (Some 11) 391 (825+i).
Definition compare i n k v :=
  row_at cells 394 (48+62*i+n) = Some (assignment k 1
    (VExprBinOp VBinEq (tap_expr 7 (op i)) (RV.lit 7 v))).
Definition control st i := flag st (jal i) || flag st (jalr i) || flag st (br i).
Definition insn st i := fst (fst (queued st i)).
Lemma cert i : (i<8)%nat -> proper 7 (op i) /\
  compare i 0 (jal i) 111 /\ compare i 1 (jalr i) 103 /\ compare i 2 (br i) 99.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma low st i : pick st 7 (op i) = insn st i mod 128.
Proof.
  pose proof (MatchExtract.nested (word st (queue_key i)) 11 32 0 7
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
  change (bitSlice (insn st i) 0 7 = pick st 7 (op i)) in A.
  rewrite <- A. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma eq7 d st i n k c :
  observed d st -> proper 7 (op i) -> compare i n k c -> 0<=c<2^7 ->
  flag st k = (insn st i mod 128 =? c).
Proof.
  intros H T W C. destruct (good_tap d st H 7 _ ltac:(lia) T) as [X E].
  rewrite <- low. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H _ _ _ _ _ _ W).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite E.
  set (x:=pick st 7 (op i)) in *.
  change (value 1 (Z.land ((Z.b2z ((x mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (x =? c))).
  rewrite (Z.mod_small _ _ X), (Z.mod_small _ _ C). destruct (x =? c);reflexivity.
Qed.
Theorem decode d st i : observed d st -> (i<8)%nat ->
  (control st i = true <-> NpcNextChain.control (insn st i)).
Proof.
  intros H I. destruct (cert i I) as (T&A&B&C).
  unfold control,NpcNextChain.control.
  rewrite (eq7 _ _ _ _ _ _ H T A ltac:(lia)),(eq7 _ _ _ _ _ _ H T B ltac:(lia)),
    (eq7 _ _ _ _ _ _ H T C ltac:(lia)), !orb_true_iff,!Z.eqb_eq. tauto.
Qed.
End PclenIdu.
