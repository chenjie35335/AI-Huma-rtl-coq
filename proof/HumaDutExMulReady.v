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
From Huma Require Import HumaDutCapture HumaDutStatusBits HumaDutExMulInsert HumaDutExMulCapture
  HumaDutExMulResult HumaDutExMulMask.
Module ExMulReady.
Import StatusBits ExMulInsert ExMulResult ExMulCapture.
Record pipe := Pipe {
  front:slot; back:slot; valid0:link; valid1:link; valid_in:link; valid_q:link;
  rem_in:link; rem_q:link }.
Definition p0 := Pipe slot00 slot01 (L 56700 365 116) (L 56712 365 118)
  (L 324379 378 25) (L 236944 849 972) (L 324377 381 579) (L 236932 849 960).
Definition p2 := Pipe slot20 slot21 (L 56784 365 124) (L 56797 365 126)
  (L 324039 378 30) (L 236957 849 985) (L 324037 381 582) (L 236945 849 973).
Definition occupied q := VExprUniOp VUniOr (join 3 2 (op (push q)) (join 2 1 (op (stim1 q)) (op (stim0 q)))).
Definition rembit q := ReadZero.t (next q) 80 0.
Definition table p :=
  drives (valid0 p) 1 (occupied (front p)) /\ atwidth (valid1 p) 1 /\
  drives (valid_in p) 2 (keep 2 (join 2 1 (op (valid1 p)) (op (valid0 p)))) /\
  Capture.ff 2 (direct (valid_q p) 2) (direct (valid_in p) 2) /\
  proper 1 (rembit (front p)) /\ proper 1 (rembit (back p)) /\
  drives (rem_in p) 2 (keep 2 (join 2 1 (tap_expr 1 (rembit (front p))) (tap_expr 1 (rembit (back p))))) /\
  Capture.ff 1 (direct (rem_q p) 1) (ReadZero.t (rem_in p) 2 1).
Lemma pack x y : field (parts x 1 1 1) 0 1 = 1 /\ field (parts 0 y 1 1) 1 1 = 0.
Proof.
  split;apply field_ext; try lia;intros i I;replace i with 0 by lia;rewrite part_bit by lia;reflexivity.
Qed.
Lemma fresh_bit x y a b c : field (packet80 x y a b c) 0 1 = 0.
Proof.
  apply field_ext; try lia. intros i I. replace i with 0 by lia. unfold packet80.
  rewrite part_bit by lia. change (0+0 <? 41) with true. cbn -[parts Z.testbit].
  rewrite part_bit by lia. change (0+0 <? 33) with true. cbn -[parts Z.testbit].
  rewrite part_bit by lia. reflexivity.
Qed.
Lemma started st after p :
  PrfEdge.timing st after -> table p -> valid_slot (front p) ->
  field (ExMulMask.data st (fresh (front p))) 0 1 = 0 ->
  injected st (front p) ->
  field (word after (id (valid_q p))) 0 1 = 1 /\ word after (id (rem_q p)) = 0.
Proof.
  intros (d & a & H & _ & R & J & U) (V & W & A & C & D & F & G & K) X Y I.
  pose proof (selected _ _ H _ X I) as L.
  destruct X as ([X _] & [X1 _] & [X2 _] & _). destruct I as (O & M & N).
  pose proof (tap_bit _ _ H _ _ _ X) as B0. rewrite O in B0.
  pose proof (tap_bit _ _ H _ _ _ X1) as B1. rewrite M in B1.
  pose proof (tap_bit _ _ H _ _ _ X2) as B2. rewrite N in B2.
  assert (P:PhysicalGuard.read d st (id (valid0 p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ V).
    unfold ev,occupied,join,op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in B0,B1,B2. rewrite B0,B1,B2. reflexivity. }
  pose proof (join_value d st 1 1 (op (valid1 p)) (op (valid0 p)) (Z.b2z (flag st (id (valid1 p)))) 1
    ltac:(lia) ltac:(lia) (tap_bit _ _ H _ _ _ W) P) as Z.
  pose proof (masked_value d st H _ 2 _ true _ A ltac:(lia) (bound _ _ 1 1 ltac:(lia) ltac:(lia)) R Z) as Z1.
  pose proof (Capture.capture _ _ _ J U _ _ _ C) as Z2.
  change (word after (id (valid_q p)) = word st (id (valid_in p))) in Z2.
  assert (DC:atwidth (valid_in p) 2) by exact (proj1 (proj1 (proj2 (proj2 C)))).
  rewrite (proj1 (typed _ _ H _ _ _ _ DC)) in Z1.
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) D)) as S.
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) F)) as T.
  change (pick st 1 (rembit (front p))) with (field (word st (id (next (front p)))) 0 1) in S.
  rewrite L,Y in S.
  pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) S T) as Z3.
  pose proof (masked_value d st H _ 2 _ true _ G ltac:(lia) (bound _ _ 1 1 ltac:(lia) ltac:(lia)) R Z3) as Z4.
  assert (DK:atwidth (rem_in p) 2) by exact (proj1 (proj1 (proj2 (proj2 K)))).
  rewrite (proj1 (typed _ _ H _ _ _ _ DK)) in Z4.
  pose proof (Capture.capture _ _ _ J U _ _ _ K) as Z5.
  change (word after (id (rem_q p)) = field (word st (id (rem_in p))) 1 1) in Z5.
  rewrite Z2,Z5. unfold word at 1 2. rewrite Z1,Z4.
  exact (pack _ _).
Qed.
Lemma table0 : table p0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma table2 : table p2. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulReady.
