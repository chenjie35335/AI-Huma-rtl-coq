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
From Huma Require Import HumaDutExMulIssue HumaDutExMulMask HumaDutExMulResult HumaDutExMulCapture
  HumaDutStatusBits HumaDutCapture.
Module ExMulDispatch.
Import ExMulIssue ExMulCapture ExMulResult StatusBits.
Record path := Path {
  pack:link; mask:link; load:link; dest:link; src1:link; src2:link; func:link; isword:link }.
Definition p0 := Path (L 52745 651 524) (L 52746 743 658) (L 329609 744 738)
  (L 236242 849 270) (L 236262 849 290) (L 236264 849 292) (L 236250 849 278) (L 236254 849 282).
Definition p2 := Path (L 52832 651 529) (L 52833 743 663) (L 329579 744 743)
  (L 236764 849 792) (L 236784 849 812) (L 236786 849 814) (L 236772 849 800) (L 236776 849 804).
Definition payload p := ExMulMask.Cat (ExMulMask.Pin 199 (ReadZero.t (pack p) 257 58))
  (ExMulMask.Cat (ExMulMask.Pin 32 (direct (mask p) 32)) (ExMulMask.Pin 26 (ReadZero.t (pack p) 257 0))).
Definition checked p :=
  ExMulMask.valid (payload p) /\ atwidth (load p) 257 /\
  drives (load p) 257 (keep 257 (ExMulMask.expr (payload p))) /\
  Capture.ff 7 (direct (dest p) 7) (ReadZero.t (load p) 257 184) /\
  Capture.ff 32 (direct (src1 p) 32) (ReadZero.t (load p) 257 152) /\
  Capture.ff 32 (direct (src2 p) 32) (ReadZero.t (load p) 257 120) /\
  Capture.ff 3 (direct (func p) 3) (ReadZero.t (load p) 257 102) /\
  Capture.ff 1 (direct (isword p) 1) (ReadZero.t (load p) 257 105).
Definition cleared v m := parts (field v 58 199) (parts m (field v 0 26) 32 26) 199 58.
Lemma high v m o w : 58<=o -> 0<w -> o+w<=257 -> field (cleared v m) o w = field v o w.
Proof.
  intros O W K. apply field_ext;try lia;[apply range_field;lia|].
  intros i I. unfold cleared. rewrite part_bit by lia.
  assert (N:(i+o <? 58) = false) by (apply Z.ltb_ge;lia).
  rewrite N,!field_bit by lia. f_equal;lia.
Qed.
Definition latched st p x y u :=
  word st (id (dest p)) = field u 158 7 /\ word st (id (src1 p)) = x /\
  word st (id (src2 p)) = y /\ word st (id (func p)) = field u 114 3 /\
  word st (id (isword p)) = field u 117 1.
Lemma dispatch st after p x y u : PrfEdge.timing st after -> checked p ->
  fields (word st (id (pack p))) x y u -> latched after p x y u.
Proof.
  intros (d & a & H & _ & R & J & U) (T & L & M & A & B & C & D & F) P.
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
  change (word after (id (dest p)) = field (word st (id (load p))) 184 7) in X0.
  change (word after (id (src1 p)) = field (word st (id (load p))) 152 32) in X1.
  change (word after (id (src2 p)) = field (word st (id (load p))) 120 32) in X2.
  change (word after (id (func p)) = field (word st (id (load p))) 102 3) in X3.
  change (word after (id (isword p)) = field (word st (id (load p))) 105 1) in X4.
  unfold latched. rewrite X0,X1,X2,X3,X4,V,!high by lia. exact P.
Qed.
Lemma checked0 : checked p0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma checked2 : checked p2. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulDispatch.
