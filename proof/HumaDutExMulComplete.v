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
From Huma Require Import HumaDutStatusBits HumaDutExMul HumaDutExMulReady.
Module ExMulComplete.
Import StatusBits ExMulReady.
Record stage := Stage {
  queue:pipe; flushing:link; conflict:link; kill:link; stay:link; survivor:link;
  ripe:link; other_surv:link; other_ripe:link; grant:link; any:link; selected:link;
  finish:link; complete:link }.
Definition p0 := Stage ExMulReady.p0 (L 56639 295 60) (L 56642 297 820) (L 56643 302 503)
  (L 56644 306 219) (L 56645 309 8) (L 56647 8 869) (L 56657 309 9)
  (L 56658 8 871) (L 56665 325 112) (L 56666 315 296) (L 56670 329 382)
  (L 56671 333 391) (L 56672 339 143).
Definition p2 := Stage ExMulReady.p2 (L 56723 295 62) (L 56726 297 822) (L 56727 302 505)
  (L 56728 306 221) (L 56729 309 10) (L 56730 8 873) (L 56741 309 11)
  (L 56742 8 875) (L 56748 325 114) (L 56749 315 299) (L 56754 329 385)
  (L 56755 333 393) (L 56756 339 154).
Definition oldest q := ReadZero.t (valid_q (queue q)) 2 0.
Definition checked q :=
  proper 1 (oldest q) /\ atwidth (conflict q) 1 /\ atwidth (rem_q (queue q)) 1 /\
  atwidth (other_surv q) 1 /\ atwidth (other_ripe q) 1 /\
  drives (flushing q) 1 (la (tap_expr 1 (oldest q)) (node 53563)) /\
  drives (kill q) 1 (la (op (flushing q)) (op (conflict q))) /\
  drives (stay q) 1 (VExprUniOp VUniNot (op (kill q))) /\
  drives (survivor q) 1 (la (tap_expr 1 (oldest q)) (op (stay q))) /\
  drives (ripe q) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (rem_q (queue q))))) /\
  drives (any q) 1 (VExprUniOp VUniOr (join 2 1 (op (other_surv q)) (op (survivor q)))) /\
  drives (selected q) 2 (VExprBinOp VBinBAnd (op (grant q)) (join 2 1 (op (other_ripe q)) (op (ripe q)))) /\
  drives (finish q) 1 (VExprUniOp VUniOr (op (selected q))) /\
  drives (complete q) 1 (la (op (any q)) (op (finish q))).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Lemma no_kill q : checked q -> flag st 53563 = false ->
  field (word st (id (valid_q (queue q)))) 0 1 = 1 ->
  B (id (survivor q)) true.
Proof.
  intros (U & C & _ & _ & _ & A & D & G & J & _) N V.
  pose proof (tap_bit _ _ H 53563 288 68 ltac:(vm_compute;auto)) as M. rewrite N in M.
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) U)) as W.
  change (pick st 1 (oldest q)) with (field (word st (id (valid_q (queue q)))) 0 1) in W.
  rewrite V in W.
  pose proof (logical d st H _ _ _ true false A W M) as X.
  pose proof (logical d st H _ _ _ false (flag st (id (conflict q))) D X (tap_bit _ _ H _ _ _ C)) as Y.
  assert (Z:B (id (stay q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y. reflexivity. }
  exact (logical d st H _ _ _ true true J W Z).
Qed.
Lemma done q : checked q ->
  (flag st (id (survivor q)) = true -> R (id (grant q)) = value 2 1) ->
  flag st 53563 = false ->
  field (word st (id (valid_q (queue q)))) 0 1 = 1 /\ word st (id (rem_q (queue q))) = 0 ->
  flag st (id (survivor q)) = true /\ flag st (id (complete q)) = true.
Proof.
  intros K P N [V M]. pose proof (no_kill q K N V) as X.
  pose proof (ReadRoute.bit_value _ _ _ _ X) as S. split;[exact S|]. specialize (P S).
  destruct K as (_ & _ & T & A & B1 & _ & _ & _ & _ & D & U & G & J & C).
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ T)) as F. rewrite M in F.
  pose proof (gate_neg _ _ H _ _ _ _ false D F) as W.
  pose proof (tap_bit _ _ H _ _ _ A) as Y.
  pose proof (tap_bit _ _ H _ _ _ B1) as Z.
  assert (E:B (id (any q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ U).
    unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y.
    rewrite X,Y. destruct (flag st (id (other_surv q)));reflexivity. }
  assert (I:R (id (selected q)) = value 2 1).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W,Z. unfold rd in P.
    rewrite W,Z,P. destruct (flag st (id (other_ripe q)));reflexivity. }
  assert (L:B (id (finish q)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ J).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in I. rewrite I. reflexivity. }
  exact (ReadRoute.bit_value d st _ true (logical d st H _ _ _ true true C E L)).
Qed.
End Run.
Lemma checked0 : checked p0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma checked2 : checked p2. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulComplete.
