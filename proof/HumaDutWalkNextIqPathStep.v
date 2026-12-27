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
From Huma Require Import HumaDutWalkNextIqBus HumaDutWalkNextIqStep
  HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutWalkNextIqPath.
Import WalkIqPath.
Module WalkIqPathStep.
Theorem edge start0 env snapshots j iq q f :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<Z.of_nat (count iq) ->
  saved (fst (snapshots (S j))) iq q f =
    bitSlice (data iq (fst (snapshots j))) (pos f+start iq q) (pos f+start iq q+bits f).
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked iq q f Q)) as E.
  unfold Capture.sample in E. rewrite fix_width in E.
  pose proof (proj1 (proj2 (proj2 (checked iq q f Q)))) as T. unfold Capture.len in T. rewrite fix_width in T.
  pose proof (proj1 (good_tap d _ H (bits f) (update iq q f) (proj1 (range f)) T)) as B.
  unfold saved,ff in *. destruct (which iq q f <? 233322);cbn [pick key offset] in E;rewrite E;
  destruct iq;unfold data; [rewrite <- (WalkIqBus.bus d _ H)|rewrite <- (MatchFtqBus.bus d _ H)|
    rewrite <- (WalkIqBus.bus d _ H)|rewrite <- (MatchFtqBus.bus d _ H)];exact (Z.mod_small _ _ B).
Qed.
Lemma written d st iq q i : observed d st -> 0<=q<Z.of_nat (count iq) -> 0<=i<447 ->
  Z.testbit (data iq st) (i+start iq q) = Z.testbit (group iq st q) i.
Proof.
  intros H Q I. destruct iq; [exact (WalkIqStep.written _ _ _ _ H Q I)|exact (MatchDiagTrace.written _ _ _ _ H Q I)].
Qed.
Lemma step start0 env snapshots j iq q f :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<Z.of_nat (count iq) ->
  view (item iq (fst (snapshots (S j))) q) f = view (group iq (fst (snapshots j)) q) f.
Proof.
  intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  rewrite (read _ _ _ _ Q),(edge _ _ _ _ _ _ _ L Q). unfold view.
  assert (A:0<=start iq q) by (destruct iq;cbn [count] in Q;unfold start,WalkIq.start,MatchFtq.start;lia).
  apply Z.bits_inj. intro i. pose proof (range f).
  rewrite !MatchDiagTrace.slice_bits by lia.
  destruct ((i <? 0) || (bits f <=? i)) eqn:E;[reflexivity|].
  rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E. rewrite Z.add_assoc. now apply (written d);try lia.
Qed.
Lemma slice x y f i : view x f=view y f -> pos f<=i<pos f+bits f ->
  Z.testbit x i = Z.testbit y i.
Proof.
  intros E I. pose proof (range f). unfold view in E.
  apply (f_equal (fun z => Z.testbit z (i-pos f))) in E. cbv beta in E.
  rewrite !MatchDiagTrace.slice_bits in E by lia.
  rewrite (proj2 (Z.ltb_ge (i-pos f) 0) ltac:(lia)),(proj2 (Z.leb_gt (bits f) (i-pos f)) ltac:(lia)) in E.
  replace (i-pos f+pos f) with i in E by lia. exact E.
Qed.
Lemma join_all x y : (forall f, view x f=view y f) ->
  StqWrite.cut x 0 130 = StqWrite.cut y 0 130.
Proof.
  intro E. rewrite !StqWrite.cut_zero by lia.
  apply Z.bits_inj'. intros i I. destruct (Z_lt_ge_dec i 130);[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low by lia.
  destruct (Z_lt_ge_dec i 32);[apply (slice _ _ _ _ (E Data0));cbn [pos bits];lia|].
  destruct (Z_lt_ge_dec i 64);[apply (slice _ _ _ _ (E Data1));cbn [pos bits];lia|].
  destruct (Z_lt_ge_dec i 96);[apply (slice _ _ _ _ (E Addr0));cbn [pos bits];lia|].
  destruct (Z_lt_ge_dec i 128);[apply (slice _ _ _ _ (E Addr1));cbn [pos bits];lia|].
  apply (slice _ _ _ _ (E Valid));cbn [pos bits];lia.
Qed.
End WalkIqPathStep.
