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
Module NpcDeepJalIbArray.
(* Physical 64 x 43-bit pre-IDU instruction queue. *)
Fixpoint check a b t := match t with
  | Leaf k w => if k <? 249543 then check_ff a (Z.to_nat (k-249543)) k w
                else check_ff b (Z.to_nat (k-249543)) k w
  | Cat x y => check a b x && check a b y && (size y <? 2^32) end.
Definition ok t := check (bank 858) (bank 858) t = true.
Lemma found p n k w : check_ff (bank p) n k w = true -> 0 < w /\ located p n k w.
Proof.
  unfold check_ff,bank,located,row_at.
  destruct (nth_error cells p) as [page|];[destruct (RV.decode page) as [rows|]|];
    try (destruct n;discriminate).
  destruct (nth_error rows n) as [[j u c a e]|];[|discriminate].
  destruct c,a;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq,Z.ltb_lt. tauto.
Qed.
Lemma known k w : ok (Leaf k w) -> 0 < w /\ exists p n, located p n k w.
Proof.
  unfold ok. cbn [check]. replace (if k <? 249543 then check_ff (bank 858) (Z.to_nat (k-249543)) k w else check_ff (bank 858) (Z.to_nat (k-249543)) k w) with (check_ff (bank 858) (Z.to_nat (k-249543)) k w) by (destruct (k <? 249543);reflexivity).
  intro E. destruct (found 858 _ _ _ E) as [A B]. split; [exact A|exists 858%nat,(Z.to_nat (k-249543));exact B].
Qed.
Lemma divide a b : ok (Cat a b) -> ok a /\ ok b /\ size b < 2^32.
Proof.
  unfold ok. cbn [check]. intro T.
  apply andb_prop in T as [T C]. apply andb_prop in T as [A B].
  exact (conj A (conj B (proj1 (Z.ltb_lt _ _) C))).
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
Fixpoint reify (a b:list RV.equation) (e:RV.expr) : tree :=
  match e with
  | VExprId k =>
    let hit := if k <? 249543 then nth_error a (Z.to_nat (k-249543))
               else nth_error b (Z.to_nat (k-249543)) in
    Leaf k (match hit with Some r => RV.width r | None => 0 end)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify a b l) (reify a b r)
  | _ => Leaf 0 0 end.
Definition array := Eval vm_compute in
  match row_at cells 95 600 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 858) (bank 858) e
  | _ => Leaf 0 0 end.
Lemma registers : ok array.
Proof. vm_compute. reflexivity. Qed.
Lemma total : size array = 2752.
Proof. vm_compute. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 6) (RV.num 43)).
Definition start q := (63-q)*43.
Definition item st q := Z.shiftr (pack st array mod 2^2752) (start q) mod 2^43.
Definition base q := nth (Z.to_nat q) [249678;249733;249788;249843;249898;249953;249978;249983;249988;249993;249683;249688;249693;249698;249703;249708;249713;249718;249723;249728;249738;249743;249748;249753;249758;249763;249768;249773;249778;249783;249793;249798;249803;249808;249813;249818;249823;249828;249833;249838;249848;249853;249858;249863;249868;249873;249878;249883;249888;249893;249903;249908;249913;249918;249923;249928;249933;249938;249943;249948;249958;249963;249968;249973] 0.
Definition field_at q o delta w :=
  match at_offset array (o + start q) with
  | Some (k,n) => (k =? base q + delta) && (n =? w)
  | None => false end.
Definition layout q :=
  field_at q 11 3 32 && field_at q 4 0 6 && field_at q 1 2 3.
Lemma all_fields : forallb (fun n => layout (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields q : 0 <= q < 64 -> layout q = true.
Proof.
  intro B. pose proof (proj1 (forallb_forall _ _) all_fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as X.
  cbv beta in X. now rewrite Z2Nat.id in X by lia.
Qed.
Lemma field_value st q o delta w n :
  0 <= q < 64 -> field_at q o delta w = true -> 0 < n <= w -> 0 <= o /\ o+n <= 43 ->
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
End NpcDeepJalIbArray.
