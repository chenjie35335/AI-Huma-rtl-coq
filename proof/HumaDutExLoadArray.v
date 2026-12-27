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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack.
Module ExLoadArray.
Import StqPack.
(* The LDQ read port and the history observer share the same 64 by 185
   bit expression. Each leaf is checked against its own declared cell. *)
Definition check_leaf rs n k w :=
  match nth_error rs n with
  | Some (RV.Eqn j u _ None _) => (j =? k) && (u =? w) && (0 <? w)
  | _ => false end.
Fixpoint check a b t := match t with
  | Leaf k w => if k <? 246510 then check_leaf a (Z.to_nat (k-244851)) k w
                else check_leaf b (Z.to_nat (k-246510)) k w
  | Cat x y => check a b x && check a b y && (size y <? 2^32) end.
Definition ok t := check (bank 855) (bank 856) t = true.
Lemma found p n k w : check_leaf (bank p) n k w = true -> 0 < w /\ located p n k w.
Proof.
  unfold check_leaf,bank,located,row_at.
  destruct (nth_error cells p) as [page|];[destruct (RV.decode page) as [rows|]|];
    try (destruct n;discriminate).
  destruct (nth_error rows n) as [[j u c a e]|];[|discriminate].
  destruct a;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq,Z.ltb_lt. tauto.
Qed.
Lemma known k w : ok (Leaf k w) -> 0 < w /\ exists p n, located p n k w.
Proof.
  unfold ok. cbn [check]. destruct (k <? 246510);
    [intro E; destruct (found 855 _ _ _ E) as [A B]|
     intro E; destruct (found 856 _ _ _ E) as [A B]];
  split; [exact A|eauto|exact A|eauto].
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
(* Recover the shape once. The checks below require every leaf to be a
   real cell and every read port to use exactly the recovered expression. *)
Fixpoint reify (a b:list RV.equation) (e:RV.expr) : tree :=
  match e with
  | VExprId k =>
    let hit := if k <? 246510 then nth_error a (Z.to_nat (k-244851))
               else nth_error b (Z.to_nat (k-246510)) in
    Leaf k (match hit with Some r => RV.width r | None => 0 end)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify a b l) (reify a b r)
  | _ => Leaf 0 0 end.
Definition array := Eval vm_compute in
  match row_at cells 493 68 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 855) (bank 856) e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 11840.
Proof. vm_compute. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 6) (RV.num 185)).
Definition start q := (63-q)*185.
Definition item st q := Z.shiftr (pack st array mod 2^11840) (start q) mod 2^185.
Definition base q := nth (Z.to_nat q)
    [245618;245893;246168;246443;246718;246993;247118;247143;
     247168;247193;245643;245668;245693;245718;245743;245768;
     245793;245818;245843;245868;245918;245943;245968;245993;
     246018;246043;246068;246093;246118;246143;246193;246218;
     246243;246268;246293;246318;246343;246368;246393;246418;
     246468;246493;246518;246543;246568;246593;246618;246643;
     246668;246693;246743;246768;246793;246818;246843;246868;
     246893;246918;246943;246968;247018;247043;247068;247093] 0.
Definition field_at q o delta w :=
  match at_offset array (o + start q) with
  | Some (k,n) => (k =? base q + delta) && (n =? w)
  | None => false end.
Definition layout q :=
  field_at q 178 14 7 && field_at q 177 13 1 && field_at q 145 1 32 &&
  field_at q 138 2 7 && field_at q 135 4 3 && field_at q 103 21 32 &&
  field_at q 102 8 1 && field_at q 70 9 32 && field_at q 68 10 1.
Lemma all_fields : forallb (fun n => layout (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields q : 0 <= q < 64 -> layout q = true.
Proof.
  intro B. pose proof (proj1 (forallb_forall _ _) all_fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as X.
  cbv beta in X. now rewrite Z2Nat.id in X by lia.
Qed.
Lemma field_value st q o delta w n :
  0 <= q < 64 -> field_at q o delta w = true -> 0 < n <= w -> 0 <= o /\ o+n <= 185 ->
  bitSlice (item st q) o (o+n) = word st (base q + delta) mod 2^n.
Proof.
  intros Q F N O. unfold field_at in F.
  destruct (at_offset array (o + start q)) as [[k u]|] eqn:E;[|discriminate].
  rewrite andb_true_iff,!Z.eqb_eq in F. destruct F as [-> ->].
  destruct (leaf_bits st _ _ _ _ registers E) as [A [B R]]. rewrite total in B.
  rewrite bitSlice_alt by lia. unfold bitSlice', item.
  replace (o+n-o) with n by lia. rewrite <- Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0).
  - now rewrite !Z.testbit_neg_r by lia.
  - destruct (Z_lt_ge_dec j n).
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
      rewrite <- (R j ltac:(lia)). f_equal. lia.
    + now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End ExLoadArray.
