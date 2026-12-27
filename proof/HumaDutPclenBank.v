From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtq.
Module PclenBank.
(* The 64 unreset FTQ halfword masks share a register page. *)
Fixpoint check a t := match t with
  | Leaf k w => check_ff a (Z.to_nat (k-254732)) k w
  | Cat x y => check a x && check a y && (size y <? 2^32) end.
Definition ok t := check (bank 862) t = true.
Lemma known k w : ok (Leaf k w) -> 0 < w /\ exists p n, located p n k w.
Proof.
  intro H. destruct (MatchFtq.found 862 (Z.to_nat (k-254732)) k w H) as [A B].
  split;[exact A|eauto].
Qed.
Lemma divide a b : ok (Cat a b) -> ok a /\ ok b /\ size b < 2^32.
Proof.
  unfold ok. cbn [check]. rewrite !andb_true_iff,Z.ltb_lt. tauto.
Qed.
Lemma positive t : ok t -> 0 < size t.
Proof.
  induction t as [k w|a A b B];intro H;cbn [size].
  - exact (proj1 (known _ _ H)).
  - destruct (divide _ _ H) as [X [Y _]]. specialize (A X). specialize (B Y). lia.
Qed.
Lemma evaluate d st t : observed d st -> ok t ->
  ev d st (expr t) = value (size t) (pack st t).
Proof.
  intro H. induction t as [k w|a A b B];intro T;cbn [size expr pack].
  - destruct (known _ _ T) as [W [p [n P]]].
    exact (proj2 (good_tap d st H w (Tap k w None p n) W (conj P eq_refl))).
  - destruct (divide _ _ T) as [X [Y L]].
    exact (LoadLogic.join_value d st _ _ _ _ _ _ (positive _ X)
      (conj (positive _ Y) L) (A X) (B Y)).
Qed.
Lemma leaf_bits st t o k w :
  ok t -> at_offset t o = Some (k,w) ->
  0 <= o /\ o + w <= size t /\
  forall j, 0 <= j < w -> Z.testbit (pack st t) (j+o) = Z.testbit (word st k) j.
Proof.
  revert o. induction t as [x y|a A b B];intros o T E;cbn [at_offset] in E;cbn [size pack].
  - destruct (o =? 0) eqn:L;[|discriminate]. apply Z.eqb_eq in L. inversion E;subst.
    split;[lia|]. split;[lia|]. intros. now rewrite Z.add_0_r.
  - destruct (divide _ _ T) as [X [Y _]]. pose proof (positive _ X). pose proof (positive _ Y).
    destruct (o <? size b) eqn:L.
    + destruct (B _ Y E) as [P [Q R]]. split;[lia|]. split;[lia|]. intros j J.
      unfold LoadLogic.parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
      exact (R _ J).
    + destruct (A _ X E) as [P [Q R]]. split;[lia|]. split;[lia|]. intros j J.
      unfold LoadLogic.parts. rewrite Z.lor_spec,Z.shiftl_spec by lia.
      rewrite (Z.mod_pow2_bits_high (pack st b)) by lia.
      rewrite Z.mod_pow2_bits_low,orb_false_r by lia.
      replace (j+o-size b) with (j+(o-size b)) by lia. exact (R _ J).
Qed.

Fixpoint reify (e:RV.expr) : tree :=
  match e with
  | VExprId k => Leaf k 8
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify l) (reify r)
  | _ => Leaf 0 0 end.
Definition array := Eval vm_compute in
  match row_at cells 222 276 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 512.
Proof. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 6) (RV.num 8)).
Definition start q := (63-q)*8.
Definition item st q := Z.shiftr (pack st array mod 2^512) (start q) mod 2^8.
Definition ids := [255120;255131;255142;255153;255164;255175;255180;255181;255182;255183;255121;255122;255123;255124;255125;255126;255127;255128;255129;255130;255132;255133;255134;255135;255136;255137;255138;255139;255140;255141;255143;255144;255145;255146;255147;255148;255149;255150;255151;255152;255154;255155;255156;255157;255158;255159;255160;255161;255162;255163;255165;255166;255167;255168;255169;255170;255171;255172;255173;255174;255176;255177;255178;255179].

Definition key q := nth (Z.to_nat q) ids 0.
Local Opaque array ids.
Lemma field q : 0<=q<64 -> at_offset array (start q) = Some (key q,8).
Proof.
  intro Q. assert (A : q = Z.of_nat (Z.to_nat q)) by lia. rewrite A. remember (Z.to_nat q) as i.
  do 64 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Lemma selected st q : 0<=q<64 -> item st q = word st (key q) mod 2^8.
Proof.
  intro Q. destruct (leaf_bits st _ _ _ _ registers (field _ Q)) as [A [B R]]. rewrite total in B.
  unfold item. apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec j 8).
    + rewrite !Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia. exact (R j ltac:(lia)).
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 64 -> E (low k 6) = value 6 (63-q) ->
  E (RV.resize 8 (port k)) = value 8 (item st q).
Proof.
  intros Q L. pose proof (evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^512)
      ((((63-q) mod 2^6)*8) mod 2^32) mod 2^8) 8 false)
    (Build_SZ (2^8-1) 8 false))) = value 8 (item st q)).
  rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*8) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
End Run.
End PclenBank.
