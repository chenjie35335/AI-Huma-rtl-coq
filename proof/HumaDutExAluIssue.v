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
From Huma Require Import HumaDutExMulDest HumaDutExMulIssue HumaDutExMulMask HumaDutExMulResult
 HumaDutExMulCapture HumaDutExMulDispatch HumaDutCapture HumaDutStatusBits.
Module ExAluIssue.
Import StatusBits ExMulCapture ExMulResult ExMulDispatch ExMulIssue.
Lemma uop_low h x y u : field (packet257 h x y u) 0 5 = field u 0 5.
Proof.
  unfold packet257. apply field_ext;[lia|lia|apply range_field;lia|].
  intros i I.
  repeat (rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end).
  rewrite !field_bit by lia. f_equal;lia.
Qed.
Lemma uop_mid h x y u o w : 26<=o -> 0<w -> o+w<=108 ->
  field (packet257 h x y u) o w = field u (o+12) w.
Proof.
  intros O W P. unfold packet257. apply field_ext;[lia|lia|apply range_field;lia|].
  intros i I.
  repeat (rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end).
  rewrite !field_bit by lia. f_equal;lia.
Qed.
Lemma clear_low v m : field (cleared v m) 0 5 = field v 0 5.
Proof.
  unfold cleared. apply field_ext;[lia|lia|apply range_field;lia|].
  intros i I.
  repeat (rewrite part_bit by lia;
    match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
      [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end).
  rewrite !field_bit by lia. f_equal;lia.
Qed.
Record extra := Extra { opkind:link; funct:link; imm:link; pcsel:link; enable:link }.
Definition sample p k o n :=
  Capture.ff n (direct k n) (ReadZero.t (load p) 257 o).
Definition valid p e := sample p (opkind e) 0 5 /\ sample p (funct e) 95 7 /\
  sample p (imm e) 106 1 /\ sample p (pcsel e) 107 1 /\ sample p (enable e) 109 1.
Definition fields after u e :=
  word after (id (opkind e)) = field u 0 5 /\ word after (id (funct e)) = field u 107 7 /\
  word after (id (imm e)) = field u 118 1 /\ word after (id (pcsel e)) = field u 119 1 /\
  word after (id (enable e)) = field u 126 1.
Lemma sampled st after p e h x y u :
  PrfEdge.timing st after -> ExMulDispatch.checked p -> valid p e ->
  word st (id (pack p)) = packet257 h x y u ->
  fields after u e.
Proof.
  intros (d & a & H & _ & R & J & U) (T & L & M & _) (A & B & C & D & F) P.
  destruct (ExMulMask.payload _ _ H _ T) as [Q Y].
  assert (Z:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
  { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) Q R Y). }
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in Z.
  assert (V:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
  { unfold word at 1. rewrite Z. reflexivity. }
  pose proof (Capture.capture _ _ _ J U _ _ _ A) as X0.
  pose proof (Capture.capture _ _ _ J U _ _ _ B) as X1.
  pose proof (Capture.capture _ _ _ J U _ _ _ C) as X2.
  pose proof (Capture.capture _ _ _ J U _ _ _ D) as X3.
  pose proof (Capture.capture _ _ _ J U _ _ _ F) as X4.
  change (word after (id (opkind e)) = field (word st (id (load p))) 0 5) in X0.
  change (word after (id (funct e)) = field (word st (id (load p))) 95 7) in X1.
  change (word after (id (imm e)) = field (word st (id (load p))) 106 1) in X2.
  change (word after (id (pcsel e)) = field (word st (id (load p))) 107 1) in X3.
  change (word after (id (enable e)) = field (word st (id (load p))) 109 1) in X4.
  unfold fields. rewrite X0,X1,X2,X3,X4,V,clear_low.
  repeat rewrite high by lia.
  rewrite P,uop_low,!uop_mid by lia.
  rewrite HumaDutExMulDest.ExMulDest.issued_bit. repeat split.
Qed.
End ExAluIssue.
