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

From Huma Require Import HumaDutWalkNextIqArray HumaDutMatchDiagField.
Import MatchDiagField WalkIq.
From Huma Require Import HumaDutWalkNextIqField HumaDutWalkNextIqBus HumaDutWalkNextIqMask
  HumaDutWalkNextBareGroup HumaDutMatchDiagTrace.
Import MatchDiagTrace WalkIqField WalkIqBus WalkIqMask.
Module WalkIqStep.
Local Opaque array.
Definition writes st q := enabled st && (q =? tail st).
Definition group st q := if writes st q then WalkGroup.source st else item st q.
Theorem edge start0 env snapshots j q f :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<16 ->
  saved (fst (snapshots (S j))) q f =
    bitSlice (data (fst (snapshots j))) (pos f+start q) (pos f+start q+bits f).
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked q f Q)) as E.
  unfold Capture.sample in E. rewrite fix_width in E.
  pose proof (proj1 (proj2 (proj2 (checked q f Q)))) as T. unfold Capture.len in T. rewrite fix_width in T.
  pose proof (proj1 (good_tap d _ H (bits f) (update q f) (proj1 (range f))
    T)) as B.
  unfold saved. unfold ff in E. rewrite <- (bus d _ H).
  destruct (which q f <? 233322);cbn [pick key offset] in E;rewrite E;exact (Z.mod_small _ _ B).
Qed.
Lemma mask_bit t q i : 0<=t<16 -> 0<=q<16 -> 0<=i<447 ->
  Z.testbit (Z.shiftl (Z.ones 447) (start t)) (i+start q) = (q =? t).
Proof.
  intros T Q I. unfold start. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
Lemma old st q i : 0<=q<16 -> 0<=i<447 ->
  Z.testbit (StqPack.pack st array) (i+start q) = Z.testbit (item st q) i.
Proof.
  intros Q I. unfold item,start. rewrite Z.mod_pow2_bits_low,Z.shiftr_spec,Z.mod_pow2_bits_low by lia.
  reflexivity.
Qed.
Lemma written d st q i : observed d st -> 0<=q<16 -> 0<=i<447 ->
  Z.testbit (data st) (i+start q) = Z.testbit (group st q) i.
Proof.
  intros H Q I. destruct (shape _ _ H) as [T M].
  assert (R:0<=i+start q<7152) by (unfold start;lia).
  unfold data,group,writes. destruct (enabled st);[|now apply old].
  unfold updated. rewrite Z.lor_spec,!Z.land_spec,invert_bit by lia.
  rewrite M,(mask_bit _ _ _ T Q I),(old _ _ _ Q I).
  rewrite (copy_bit 4 _ (15-q) i I R). destruct (q =? tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem step start0 env snapshots j q f :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<16 ->
  view (item (fst (snapshots (S j))) q) f = view (group (fst (snapshots j)) q) f.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  unfold view. rewrite (read _ _ _ Q),(edge _ _ _ _ _ _ L Q).
  apply Z.bits_inj. intro i. pose proof (range f).
  rewrite !slice_bits by (unfold start;lia).
  destruct ((i <? 0) || (bits f <=? i)) eqn:E;[reflexivity|].
  rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E. rewrite Z.add_assoc. now apply (written d);try lia.
Qed.
End WalkIqStep.
