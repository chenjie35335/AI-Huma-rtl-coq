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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
Module MatchHold.
Definition hold := Eval vm_compute in
  match row_at cells 129 859 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprCond _ _ e)) _)) =>
    reify (bank 846) (bank 847) e
  | _ => Leaf 0 0 end.
Definition reset_bus o := Tap 329272 447 (Some o) 131 144.
Definition hold_reg k w := Tap k w None 847 (Z.to_nat (k-233322)).
Fixpoint wired t o :=
  match t with
  | Leaf k w => Capture.ff w (hold_reg k w) (reset_bus o) /\ Capture.shifted w (reset_bus o)=false
  | Cat a b => wired a (o+size b) /\ wired b o
  end.
Lemma cert : size hold = 447 /\ ok hold /\ wired hold 0 /\
  row_at cells 129 859 = Some (assignment 177203 447 (VExprCond (node 158741) (node 177202) (expr hold))) /\
  row_at cells 124 325 = Some (assignment 177202 447 (VExprCond (node 158769) (node 177195) (node 177201))) /\
  row_at cells 131 144 = Some (assignment 329272 447 (VExprCond (node 2) (node 177203) (RV.lit 447 0))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Local Opaque hold.
Definition ready st := flag st 158741.
Definition front st := if flag st 158769 then word st 177195 else word st 177201.
Definition held st := pack st hold.
Lemma allocation d st : observed d st ->
  payload st = if ready st then front st else held st.
Proof.
  intro H. destruct cert as [S [T [_ [A [B _]]]]].
  pose proof (contents d st H hold T) as C. rewrite S in C.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ B ltac:(lia)
    (tap_bit d st H 158769 122 240 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 177195 447 105 691 ltac:(vm_compute;auto))
    (PhysicalPc.get d st H 177201 447 106 173 ltac:(vm_compute;auto))) as F.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A ltac:(lia)
    (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto)) F C)).
Qed.
Lemma held_bit d st after t o :
  observed d st -> DutEdge.updates d st after -> ok t -> wired t o -> 0<=o ->
  forall i, 0<=i<size t -> Z.testbit (pack after t) i = Z.testbit (word st 329272) (i+o).
Proof.
  intros H U. revert o. induction t as [k w|a A b B];intros o T J O i I;cbn [size pack] in *.
  - destruct J as [L N]. pose proof (Capture.capture _ _ _ H U _ _ _ L) as E.
    unfold Capture.sample in E. rewrite N in E.
    change (word after k=bitSlice (word st 329272) o (o+w)) in E.
    rewrite E,MatchDiagTrace.slice_bits by lia.
    rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)), (proj2 (Z.leb_gt w i) ltac:(lia)). reflexivity.
  - destruct (divide _ _ T) as [X [Y _]]. destruct J as [P Q].
    pose proof (positive _ Y). unfold parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec i (size b)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. apply B;assumption || lia.
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ i),orb_false_r,Z.mod_pow2_bits_low by lia.
      rewrite (A _ X P ltac:(lia) (i-size b) ltac:(lia)). f_equal. lia.
Qed.
Theorem edge start env snapshots j : DutTrace.legal start env snapshots (S j) ->
  held (fst (snapshots (S j))) = if flag (env j) 2 then payload (fst (snapshots j)) else 0.
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct cert as [W [T [J [_ [_ C]]]]].
  destruct (Stq.on_trace _ _ _ _ L) as [d' [H' _]].
  assert (E:held (fst (snapshots (S j))) = word (fst (snapshots j)) 329272).
  { pose proof (proj1 (contents _ _ H' _ T)) as X. rewrite W in X.
    pose proof (proj1 (PhysicalPc.get _ _ H 329272 447 131 144 ltac:(vm_compute;auto))) as Y.
    unfold held. apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
    destruct (Z_lt_ge_dec i 447).
    - rewrite (held_bit _ _ _ _ _ H U T J ltac:(lia) i ltac:(lia)), Z.add_0_r. reflexivity.
    - rewrite <- (Z.mod_small _ _ X), <- (Z.mod_small _ _ Y). now rewrite !Z.mod_pow2_bits_high by lia. }
  rewrite E. destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a [D [A K]]].
  destruct (K _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R:PhysicalGuard.read a (fst (snapshots j)) 2 (flag (env j) 2)).
  { unfold flag,word. rewrite Z. pose proof (eq_trans (A _ _ _ Retire.reset_row) Z) as V.
    assert (z=0 \/ z=1) as [-> | ->] by lia;exact V. }
  assert (Zero : good a (fst (snapshots j)) 447 (RV.lit 447 0) 0) by (split;[lia|reflexivity]).
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ D _ _ _ _ _ _ _ _ _ _ C ltac:(lia) R
    (PhysicalPc.get _ _ D 177203 447 129 859 ltac:(vm_compute;auto)) Zero)).
Qed.
End MatchHold.
