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
From Huma Require Import HumaDutMatchFtq HumaDutMatchF2B HumaDutStqPack HumaDutMatchFtqLogic
  HumaDutMatchF2BMask HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutLoadCore.
Import StqPack LoadLogic MatchFtq MatchF2B MatchF2BMask.
Module MatchF2BEdge.
Definition next_bus o := Tap 329273 3576 (Some o) 131 137.
Definition hold_reg k w := Tap k w None 846 (Z.to_nat (k-231966)).
Fixpoint wired t o :=
  match t with
  | Leaf k w => Capture.ff w (hold_reg k w) (next_bus o) /\ Capture.shifted w (next_bus o)=false
  | Cat a b => wired a (o+size b) /\ wired b o
  end.
Fixpoint verify (rs:list RV.equation) t o :=
  match t with
  | Leaf k w => nth_error rs (Z.to_nat (k-231966)) =
     Some (RV.Eqn k w true None (RV.resize w (tap_expr w (next_bus o)))) /\
     w<>6 /\ 0<w /\ 0<=o /\ o+w<=3576
  | Cat a b => verify rs a (o+size b) /\ verify rs b o
  end.
Lemma wired_ok t o : verify (bank 846) t o -> wired t o.
Proof.
  revert o. induction t as [k w|a A b B];intros o T;cbn [verify] in T;cbn [wired].
  - destruct T as (E&N&X&Y&Z).
    assert (S:Capture.shifted w (next_bus o)=false).
    { unfold Capture.shifted,next_bus. cbn [Bus.offset Bus.size]. now rewrite (proj2 (Z.eqb_neq _ _) N). }
    split;[|exact S]. unfold Capture.ff,Capture.len,Capture.rhs. rewrite S.
    split;[reflexivity|]. split;[exact X|]. split.
    + unfold proper,next_bus. cbn [Bus.offset Bus.size key Bus.page Bus.index].
      split;[vm_compute;auto|lia].
    + unfold hold_reg,row_at. cbn [key Bus.page Bus.index]. unfold bank in E.
      destruct (nth_error cells 846) as [s|];[destruct (RV.decode s)|];try exact E;
        destruct (Z.to_nat _);discriminate.
  - destruct T. split;auto.
Qed.
Lemma checked : wired queue 0.
Proof. apply wired_ok. vm_compute;repeat constructor;discriminate. Qed.
Local Opaque queue.
Lemma held_bit d st after t o :
  observed d st -> DutEdge.updates d st after -> ok t -> wired t o -> 0<=o ->
  forall i, 0<=i<size t -> Z.testbit (pack after t) i = Z.testbit (word st 329273) (i+o).
Proof.
  intros H U. revert o. induction t as [k w|a A b B];intros o T J O i I;cbn [size pack] in *.
  - destruct J as [L N]. pose proof (Capture.capture _ _ _ H U _ _ _ L) as E.
    unfold Capture.sample in E. rewrite N in E.
    change (word after k=bitSlice (word st 329273) o (o+w)) in E.
    rewrite E,MatchDiagTrace.slice_bits by lia.
    rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)), (proj2 (Z.leb_gt w i) ltac:(lia)). reflexivity.
  - destruct (divide _ _ T) as [X [Y _]]. destruct J as [P Q].
    pose proof (positive _ Y). unfold parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec i (size b)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. apply B;assumption || lia.
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ i),orb_false_r,Z.mod_pow2_bits_low by lia.
      rewrite (A _ X P ltac:(lia) (i-size b) ltac:(lia)). f_equal. lia.
Qed.
Definition writes st q := enabled st && (q =? tail st).
Definition group st q := if writes st q then payload st else entry st q.
Lemma old st q i : 0<=q<8 -> 0<=i<447 ->
  Z.testbit (StqPack.pack st queue) (i+start q) = Z.testbit (entry st q) i.
Proof.
  intros Q I. unfold entry,start. rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
  reflexivity.
Qed.
Lemma mask_bit t q i : 0<=t<8 -> 0<=q<8 -> 0<=i<447 ->
  Z.testbit (Z.shiftl (Z.ones 447) (start t)) (i+start q) = (q =? t).
Proof.
  intros T Q I. unfold start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma written d st q i : observed d st -> 0<=q<8 -> 0<=i<447 ->
  Z.testbit (data st) (i+start q) = Z.testbit (group st q) i.
Proof.
  intros H Q I. destruct (shape _ _ H) as [T M].
  assert (R:0<=i+start q<3576) by (unfold start;lia).
  unfold data,group,writes. destruct (enabled st);[|now apply old].
  unfold updated. rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia.
  rewrite M,(mask_bit _ _ _ T Q I),(old _ _ _ Q I).
  rewrite (MatchFtqEdge.copy_bit 3 _ (7-q) i I R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem edge start0 env snapshots j q :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<8 ->
  entry (fst (snapshots (S j))) q = group (fst (snapshots j)) q.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  set (st:=fst (snapshots j)) in *. set (next:=fst (snapshots (S j))) in *.
  assert (A:0<=entry next q<2^447) by (apply Z.mod_pos_bound;lia).
  assert (B:0<=group st q<2^447).
  { unfold group. destruct (writes st q).
    - exact (proj1 (PhysicalPc.get d st H 177195 447 105 691 ltac:(vm_compute;auto))).
    - apply Z.mod_pos_bound;lia. }
  apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec i 447).
  - assert (R:0<=i+start q<size queue) by (rewrite total;unfold start;lia).
    rewrite <- (old next q i Q ltac:(lia)),(held_bit _ _ _ _ _ H U registers checked ltac:(lia) _ R),
      Z.add_0_r,(bus _ _ H). apply (written d);try assumption;lia.
  - rewrite <- (Z.mod_small _ _ A), <- (Z.mod_small _ _ B). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End MatchF2BEdge.
