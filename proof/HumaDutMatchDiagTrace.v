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
From Huma Require Import HumaDutMatchDiagField HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import MatchDiagField.
Module MatchDiagTrace.
Local Opaque array.
Definition view x f := bitSlice x (pos f) (pos f+bits f).
Definition group st q := if MatchFtqEdge.writes st q then payload st else item st q.
Lemma slice_bits x o w i : 0<=o -> 0<w ->
  Z.testbit (bitSlice x o (o+w)) i =
  if (i <? 0) || (w <=? i) then false else Z.testbit x (i+o).
Proof.
  intros O W. rewrite bitSlice_alt by lia. unfold bitSlice'. replace (o+w-o) with w by lia.
  rewrite <- Z.shiftr_div_pow2 by lia.
  destruct (i <? 0) eqn:I;[apply Z.ltb_lt in I;now rewrite Z.testbit_neg_r by lia|].
  apply Z.ltb_ge in I. destruct (w <=? i) eqn:J.
  - apply Z.leb_le in J. now rewrite Z.mod_pow2_bits_high by lia.
  - apply Z.leb_gt in J. now rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
Qed.
Lemma old st q i : 0<=q<64 -> 0<=i<447 ->
  Z.testbit (StqPack.pack st array) (i+start q) = Z.testbit (item st q) i.
Proof.
  intros Q I. unfold item,start. rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
  reflexivity.
Qed.
Lemma written d st q i : observed d st -> 0<=q<64 -> 0<=i<447 ->
  Z.testbit (data st) (i+start q) = Z.testbit (group st q) i.
Proof.
  intros H Q I. destruct (shape _ _ H) as [T M].
  assert (R:0<=i+start q<28608) by (unfold start;lia).
  unfold data,group,MatchFtqEdge.writes. destruct (enabled st);[|now apply old].
  unfold updated. rewrite Z.lor_spec,!Z.land_spec,invert_bit by lia.
  rewrite M,(mask_bit _ _ _ T Q I),(old _ _ _ Q I).
  rewrite (copy_bit 6 _ (63-q) i I R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem step start0 env snapshots j q f :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<64 ->
  view (item (fst (snapshots (S j))) q) f = view (group (fst (snapshots j)) q) f.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  unfold view. rewrite (read _ _ _ Q),(edge _ _ _ _ _ _ L Q).
  apply Z.bits_inj. intro i. pose proof (range f).
  rewrite !slice_bits by (unfold start;lia).
  destruct ((i <? 0) || (bits f <=? i)) eqn:E;[reflexivity|].
  rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E. rewrite Z.add_assoc. now apply (written d);try lia.
Qed.
Fixpoint history (snapshots:nat->IFF) j q :=
  match j with
  | O => item (fst (snapshots O)) q
  | S n => let st:=fst (snapshots n) in
    if MatchFtqEdge.writes st q then payload st else history snapshots n q
  end.
Theorem replay start0 env snapshots j q f :
  DutTrace.legal start0 env snapshots j -> 0<=q<64 ->
  view (item (fst (snapshots j)) q) f = view (history snapshots j q) f.
Proof.
  intros L Q. induction j as [|j IH];[reflexivity|].
  rewrite (step _ _ _ _ _ _ L Q). unfold group. cbn [history].
  destruct (MatchFtqEdge.writes _ _);[reflexivity|exact (IH (DutEdge.previous _ _ _ _ L))].
Qed.
Lemma latest snapshots j q h : MatchFtqOrigin.last_write snapshots j q h ->
  history snapshots j q = payload (fst (snapshots h)).
Proof.
  induction j as [|j IH];intros [A [B C]];[lia|].
  unfold MatchReplay.at_cycle in B,C. cbn [history]. destruct (Nat.eq_dec h j) as [->|D];[now rewrite B|].
  rewrite (C j ltac:(lia)). apply IH. split;[lia|]. split;[exact B|]. intros. apply C. lia.
Qed.
End MatchDiagTrace.
