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
From Huma Require Import HumaDutStq.
Import Stq.
Module StqPack.
(* The 64 x 166-bit vector is concatenated as an unbalanced binary
   tree. Its nodes need not respect the boundaries between STQ entries. *)
Inductive tree := Leaf (k w : Z) | Cat (upper lower : tree).
Fixpoint size t := match t with
  | Leaf _ w => w | Cat a b => size a + size b end.
Fixpoint expr t := match t with
  | Leaf k _ => node k
  | Cat a b => join (size t) (size b) (expr a) (expr b) end.
Fixpoint at_offset t o := match t with
  | Leaf k w => if o =? 0 then Some (k,w) else None
  | Cat a b => if o <? size b then at_offset b o else at_offset a (o - size b) end.
Fixpoint pack st t := match t with
  | Leaf k _ => word st k
  | Cat a b => LoadLogic.parts (pack st a) (pack st b) (size a) (size b) end.
Definition bank (p:nat) := match nth_error cells p with
  | Some page => match RV.decode page with Some rs => rs | None => [] end
  | None => [] end.
Definition check_ff rs n k w :=
  match nth_error rs n with
  | Some (RV.Eqn j u true None _) => (j =? k) && (u =? w) && (0 <? w)
  | _ => false end.
Fixpoint check a b t := match t with
  | Leaf k w => if k <? 248067 then check_ff a (Z.to_nat (k-246510)) k w
                else check_ff b (Z.to_nat (k-248067)) k w
  | Cat x y => check a b x && check a b y && (size y <? 2^32) end.
Definition ok t := check (bank 856) (bank 857) t = true.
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
  unfold ok. cbn [check]. destruct (k <? 248067);
    [intro E; destruct (found 856 _ _ _ E) as [A B]|
     intro E; destruct (found 857 _ _ _ E) as [A B]];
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
End StqPack.
