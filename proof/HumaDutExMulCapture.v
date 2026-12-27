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
From Huma Require Import HumaDutCapture HumaDutExMulInsert HumaDutExMulResult HumaDutStatusBits.
Module ExMulCapture.
Import ExMulResult StatusBits.
Definition packed x y := parts (field x 1 79) (field y 1 79) 79 79.
Lemma projected x y :
  field (packed x y) 126 32 = field x 48 32 /\
  field (packed x y) 112 7 = field x 34 7 /\
  field (packed x y) 47 32 = field y 48 32 /\
  field (packed x y) 33 7 = field y 34 7.
Proof.
  unfold packed. repeat split; apply field_ext;try lia;try (apply range_field;lia);
    intros i I; rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia end;
    rewrite !field_bit by lia;f_equal;lia.
Qed.
Definition direct l w := Tap (id l) w None (page l) (idx l).
Definition bank k a b :=
  proper 79 (ReadZero.t a 80 1) /\ proper 79 (ReadZero.t b 80 1) /\ atwidth k 158 /\
  drives k 158 (ReadZero.keep 158 (join 158 79 (tap_expr 79 (ReadZero.t a 80 1)) (tap_expr 79 (ReadZero.t b 80 1)))).
Definition samples k x y i n :=
  Capture.ff 32 (direct x 32) (ReadZero.t k 158 i) /\ Capture.ff 7 (direct y 7) (ReadZero.t k 158 n).
Definition contents st after a b x y z w :=
  word after x = field (word st a) 48 32 /\ word after y = field (word st a) 34 7 /\
  word after z = field (word st b) 48 32 /\ word after w = field (word st b) 34 7.
Lemma capture st after k a b x y z w :
  PrfEdge.timing st after -> bank k a b -> samples k x y 126 112 -> samples k z w 47 33 ->
  contents st after (id a) (id b) (id x) (id y) (id z) (id w).
Proof.
  intros (d & f & H & _ & R & J & U) (A & B & L & D) [X Y] [Z W].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) A) as [_ V].
  pose proof (good_tap _ _ H 79 _ ltac:(lia) B) as [_ Q].
  pose proof (join_value d st 79 79 _ _ _ _ ltac:(lia) ltac:(lia) V Q) as T.
  pose proof (masked_value d st H k 158 _ true _ D ltac:(lia)
    (StatusBits.bound _ _ 79 79 ltac:(lia) ltac:(lia)) R T) as K.
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in K.
  assert (M:word st (id k) = packed (word st (id a)) (word st (id b))).
  { unfold word at 1. rewrite K. reflexivity. }
  destruct (projected (word st (id a)) (word st (id b))) as (I & O & P & S).
  pose proof (Capture.capture _ _ _ J U _ _ _ X) as AX.
  pose proof (Capture.capture _ _ _ J U _ _ _ Y) as AY.
  pose proof (Capture.capture _ _ _ J U _ _ _ Z) as AZ.
  pose proof (Capture.capture _ _ _ J U _ _ _ W) as AW.
  change (word after (id x) = field (word st (id k)) 126 32) in AX.
  change (word after (id y) = field (word st (id k)) 112 7) in AY.
  change (word after (id z) = field (word st (id k)) 47 32) in AZ.
  change (word after (id w) = field (word st (id k)) 33 7) in AW.
  unfold contents. rewrite AX,AY,AZ,AW,M. auto.
Qed.
Lemma p0 st after : PrfEdge.timing st after ->
  contents st after 56699 56711 236937 236936 236942 236941.
Proof.
  intro T. exact (capture _ _ (L 324378 381 580) (L 56699 380 147) (L 56711 380 148)
      (L 236937 849 965) (L 236936 849 964) (L 236942 849 970) (L 236941 849 969)
      T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)
      ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma p2 st after : PrfEdge.timing st after ->
  contents st after 56783 56796 236950 236949 236955 236954.
Proof.
  intro T. exact (capture _ _ (L 324038 381 583) (L 56783 380 150) (L 56796 380 151)
      (L 236950 849 978) (L 236949 849 977) (L 236955 849 983) (L 236954 849 982)
      T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)
      ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End ExMulCapture.
