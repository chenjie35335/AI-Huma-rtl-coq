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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutCapture HumaDutStatusBits HumaDutExMulMask HumaDutExMulWinner
 HumaDutExMulResult HumaDutExMulIssue HumaDutExMulInsert HumaDutExMulDispatch HumaDutExMulCapture.
Module ExMulDest.
Import ExMulResult StatusBits.
Ltac project :=
  apply field_ext;try lia;
  intros i I;replace i with 0 by lia;
  repeat (rewrite part_bit by lia;
      match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
        [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end);
  try rewrite !field_bit by lia;reflexivity.
Lemma issued_bit h x y u :
  field (ExMulIssue.packet257 h x y u) 109 1 = field u 126 1.
Proof.
  unfold ExMulIssue.packet257. pose proof (range_field u 126 1 ltac:(lia) ltac:(lia)). project.
Qed.
Lemma insert_bit x y a b c : b=1 ->
  field (ExMulInsert.packet80 x y a b c) 33 1 = 1.
Proof. intros ->. unfold ExMulInsert.packet80. project. Qed.
Lemma front_bit x y :
  field (ExMulCapture.packed x y) 111 1 = field x 33 1.
Proof.
  unfold ExMulCapture.packed. pose proof (range_field x 33 1 ltac:(lia) ltac:(lia)). project.
Qed.
Lemma grant_bit x y a b c : b=1 -> field (packet79 x y a b c) 32 1 = 1.
Proof. intros ->. unfold packet79. project. Qed.
Import ExMulCapture.
Lemma dispatch st after p l : PrfEdge.timing st after -> ExMulDispatch.checked p ->
  Capture.ff 1 (direct l 1) (ReadZero.t (ExMulDispatch.load p) 257 109) ->
  word after (id l) = field (word st (id (ExMulDispatch.pack p))) 109 1.
Proof.
  intros (d & a & H & _ & R & J & U) (T & L & M & _) F.
  destruct (ExMulMask.payload _ _ H _ T) as [Q Y].
  assert (Z:rd d st (id (ExMulDispatch.load p)) = value 257
    (ExMulDispatch.cleared (word st (id (ExMulDispatch.pack p))) (word st (id (ExMulDispatch.mask p))))).
  { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) Q R Y). }
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in Z.
  pose proof (Capture.capture _ _ _ J U _ _ _ F) as X.
  change (word after (id l) = field (word st (id (ExMulDispatch.load p))) 109 1) in X.
  rewrite X. unfold word at 1. rewrite Z. apply ExMulDispatch.high;lia.
Qed.
Lemma latch st after k a b l : PrfEdge.timing st after -> bank k a b ->
  Capture.ff 1 (direct l 1) (ReadZero.t k 158 111) ->
  word after (id l) = field (word st (id a)) 33 1.
Proof.
  intros (d & f & H & _ & R & J & U) (A & B & L & D) X.
  pose proof (good_tap _ _ H 79 _ ltac:(lia) A) as [_ V].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) B) as [_ Q].
  pose proof (join_value d st 79 79 _ _ _ _ ltac:(lia) ltac:(lia) V Q) as T.
  pose proof (masked_value d st H k 158 _ true _ D ltac:(lia)
    (StatusBits.bound _ _ 79 79 ltac:(lia) ltac:(lia)) R T) as K.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in K.
  pose proof (Capture.capture _ _ _ J U _ _ _ X) as E.
  change (word after (id l) = field (word st (id k)) 111 1) in E.
  rewrite E. unfold word at 1. rewrite K. exact (front_bit (word st (id a)) (word st (id b))).
Qed.
Lemma dest0 st ex after d a b :
  PrfEdge.timing st ex -> PrfEdge.timing ex after ->
  observed d st -> observed a ex -> observed b after ->
  flag st 52741 = true -> field (word st 16304) 126 1 = 1 ->
  ExMulInsert.injected ex ExMulInsert.slot00 ->
  flag after 56645 = true -> flag after 56672 = true ->
  field (word after 53201) 145 1 = 1.
Proof.
  intros T R H J K M V I S C.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H ExMulIssue.chosen0 M) as F.
  change (word st 52745 = ExMulIssue.packet257
     (ExMulMask.data st (match ExMulIssue.fresh0 with ExMulMask.Cat q _ => q | q => q end))
     (word st 333944) (word st 332044) (word st 16304)) in F.
  pose proof (dispatch _ _ _ (L 236241 849 269) T ExMulDispatch.checked0 ltac:(vm_compute;repeat constructor;discriminate)) as D.
  change (word ex 236241 = field (word st 52745) 109 1) in D.
  rewrite F,issued_bit,V in D.
  pose proof (ExMulInsert.selected _ _ J _ ExMulInsert.valid00 I) as G.
  change (word ex 56699 = ExMulInsert.packet80 (word ex 324545) (word ex 236242) (word ex 236259)
    (word ex 236241) (word ex 52739)) in G.
  pose proof (latch _ _ (L 324378 381 580) (L 56699 380 147) (L 56711 380 148) (L 236935 849 963)
    R ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as E.
  change (word after 236935 = field (word ex 56699) 33 1) in E.
  rewrite G,insert_bit in E by exact D.
  pose proof (ExMulWinner.winner56669 _ _ K S) as Q.
  change (word after 56669 = packet79 (word after 236937) (word after 236936) (word after 236938)
     (word after 236935) (word after 56650)) in Q.
  pose proof (ExMulWinner.winner53201 _ _ K C) as W.
  change (word after 53201 = packet193 (word after 56672) (word after 56669)) in W.
  rewrite W,(proj1 (proj2 (proj2 (projection _ _)))),Q. apply grant_bit. exact E.
Qed.
Lemma dest2 st ex after d a b :
  PrfEdge.timing st ex -> PrfEdge.timing ex after ->
  observed d st -> observed a ex -> observed b after ->
  flag st 52828 = true -> field (word st 16623) 126 1 = 1 ->
  ExMulInsert.injected ex ExMulInsert.slot20 ->
  flag after 56729 = true -> flag after 56756 = true ->
  field (word after 53218) 145 1 = 1.
Proof.
  intros T R H J K M V I S C.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H ExMulIssue.chosen2 M) as F.
  change (word st 52832 = ExMulIssue.packet257
     (ExMulMask.data st (match ExMulIssue.fresh2 with ExMulMask.Cat q _ => q | q => q end))
     (word st 333694) (word st 331898) (word st 16623)) in F.
  pose proof (dispatch _ _ _ (L 236763 849 791) T ExMulDispatch.checked2 ltac:(vm_compute;repeat constructor;discriminate)) as D.
  change (word ex 236763 = field (word st 52832) 109 1) in D.
  rewrite F,issued_bit,V in D.
  pose proof (ExMulInsert.selected _ _ J _ ExMulInsert.valid20 I) as G.
  change (word ex 56783 = ExMulInsert.packet80 (word ex 324233) (word ex 236764) (word ex 236781)
    (word ex 236763) (word ex 52826)) in G.
  pose proof (latch _ _ (L 324038 381 583) (L 56783 380 150) (L 56796 380 151) (L 236948 849 976)
    R ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as E.
  change (word after 236948 = field (word ex 56783) 33 1) in E.
  rewrite G,insert_bit in E by exact D.
  pose proof (ExMulWinner.winner56752 _ _ K S) as Q.
  change (word after 56752 = packet79 (word after 236950) (word after 236949) (word after 236951)
     (word after 236948) (word after 56733)) in Q.
  pose proof (ExMulWinner.winner53218 _ _ K C) as W.
  change (word after 53218 = packet193 (word after 56756) (word after 56752)) in W.
  rewrite W,(proj1 (proj2 (proj2 (projection _ _)))),Q. apply grant_bit. exact E.
Qed.
End ExMulDest.
