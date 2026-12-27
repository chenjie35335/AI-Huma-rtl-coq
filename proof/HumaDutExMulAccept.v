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
From Huma Require Import HumaDutExMulInsert HumaDutExMulTrace.
Module ExMulAccept.
Import ExMulInsert ExMulTrace.
Record count := Count {
  keep:link; accept:link; lo:link; total:link; rank0:link; rank:link;
  empty:link; one:link; rank1:link; first:slot; second:slot }.
Definition p0 := Count (L 56678 357 299) (L 56683 325 113)
   (L 56679 358 125) (L 56680 359 86) (L 56687 358 126) (L 56688 359 87)
   (L 56692 360 85) (L 56705 360 86) (L 56702 360 88) slot00 slot01.
Definition p2 := Count (L 56760 357 300) (L 56765 325 115)
   (L 56761 358 129) (L 56762 359 90) (L 56771 358 130) (L 56772 359 91)
   (L 56777 360 90) (L 56790 360 91) (L 56788 360 93) slot20 slot21.
Definition keep_bit p n := VExprPriSelectConstRange (op (keep p)) (RV.num n) (RV.num n).
Definition add a b : RV.expr := VExprBinOp VBinAdd a b.
Definition up a := join 2 1 (RV.lit 1 0) a.
Definition eq1 a := VExprBinOp VBinEq (op a) (RV.lit 2 1).
Definition table p :=
  atwidth (keep p) 2 /\ atwidth (accept p) 1 /\
  drives (lo p) 2 (add (RV.lit 2 0) (up (keep_bit p 0))) /\
  drives (total p) 2 (add (op (lo p)) (up (keep_bit p 1))) /\
  drives (rank0 p) 2 (add (RV.lit 2 0) (up (keep_bit p 0))) /\
  drives (rank p) 2 (add (op (rank0 p)) (RV.lit 2 0)) /\
  drives (empty p) 1 (VExprUniOp VUniNot (op (total p))) /\
  drives (one p) 1 (eq1 (total p)) /\ drives (rank1 p) 1 (eq1 (rank p)) /\
  drives (stim0 (first p)) 1 (la (keep_bit p 0) (node 56773)) /\
  drives (stim1 (first p)) 1 (la (keep_bit p 1) (node (if id (keep p) =? 56678 then 56690 else 56775))) /\
  drives (push (first p)) 1 (la (op (accept p)) (op (empty p))) /\
  drives (stim0 (second p)) 1 (la (keep_bit p 0) (node 56786)) /\
  drives (stim1 (second p)) 1 (la (keep_bit p 1) (op (rank1 p))) /\
  drives (push (second p)) 1 (la (op (accept p)) (op (one p))).
Lemma valid0 : table p0. Proof. vm_compute;repeat constructor. Qed.
Lemma valid2 : table p2. Proof. vm_compute;repeat constructor. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Lemma zero_rank : B 56786 false.
Proof.
  assert (U:R 56768 = value 2 0).
  { apply (Frame.compute _ _ H 56768 2 0 286 (add (RV.lit 2 0) (RV.lit 2 0)) 0 ltac:(vm_compute;reflexivity)).
    reflexivity. }
  assert (V:R 56769 = value 2 0).
  { apply (Frame.compute _ _ H 56769 2 8 877 (add (node 56768) (RV.lit 2 0)) 0 ltac:(vm_compute;reflexivity)).
    unfold ev,add,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U. rewrite U. reflexivity. }
  apply (Frame.compute _ _ H 56786 1 32 404 (VExprBinOp VBinEq (node 56769) (RV.lit 2 1)) 0 ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V. reflexivity.
Qed.
Lemma rank_exists p : p=p0 \/ p=p2 ->
  exists x, B (if id (keep p) =? 56678 then 56690 else 56775) x.
Proof.
  intros [->| ->].
  - eexists. exact (tap_bit _ _ H 56690 360 87 ltac:(vm_compute;auto)).
  - eexists. exact (tap_bit _ _ H 56775 360 92 ltac:(vm_compute;auto)).
Qed.
Ltac eval_step T :=
  apply (Frame.compute _ _ H _ _ _ _ _ _ T);
  unfold ev,add,keep_bit,up,join,eq1,op,node,RV.resize,RV.cast;
  cbn [evalExpr]; unfold rd in *;
  repeat match goal with | P:_ = value _ _ |- _ => progress rewrite P end; reflexivity.
Lemma push0 p : p=p0 \/ p=p2 -> table p ->
  flag st (id (accept p)) = true -> word st (id (keep p)) = 0 ->
  injected st (first p).
Proof.
  intros D (K & A & L & C & _ & _ & Z & _ & _ & X & Y & U & _) M N.
  pose proof (tap_bit _ _ H _ _ _ A) as T. rewrite M in T.
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ K)) as W. rewrite N in W.
  assert (Q:R (id (lo p)) = value 2 0) by eval_step L.
  assert (S:R (id (total p)) = value 2 0) by eval_step C.
  assert (F:B (id (empty p)) true) by eval_step Z.
  assert (I:E (keep_bit p 0) = value 1 0 /\ E (keep_bit p 1) = value 1 0).
  { unfold ev,keep_bit,op,node. cbn [evalExpr]. unfold rd in W. rewrite W. split;reflexivity. }
  destruct (rank_exists _ D) as [b J].
  unfold injected. repeat split;apply (ReadRoute.bit_value d st).
  - exact (logical d st H _ _ _ false (flag st 56773) X (proj1 I) (tap_bit _ _ H 56773 32 403 ltac:(vm_compute;auto))).
  - exact (logical d st H _ _ _ false b Y (proj2 I) J).
  - exact (logical d st H _ _ _ true true U T F).
Qed.
Lemma push1 p : table p ->
  flag st (id (accept p)) = true ->
  (word st (id (keep p)) = 1 \/ word st (id (keep p)) = 2) ->
  injected st (second p).
Proof.
  intros (K & A & L & C & E0 & E1 & _ & O & G & _ & _ & _ & X & Y & U) M N.
  pose proof (tap_bit _ _ H _ _ _ A) as T. rewrite M in T.
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ K)) as W.
  set (b := word st (id (keep p)) =? 1).
  assert (V:R (id (keep p)) = value 2 (if b then 1 else 2)).
  { unfold b. destruct N as [N|N];rewrite N in W |- *;exact W. }
  clear W.
  assert (Q:R (id (lo p)) = value 2 (Z.b2z b)) by (destruct b;eval_step L).
  assert (S:R (id (total p)) = value 2 1) by (destruct b;eval_step C).
  assert (F:B (id (one p)) true) by eval_step O.
  assert (D:R (id (rank0 p)) = value 2 (Z.b2z b)) by (destruct b;eval_step E0).
  assert (J:R (id (rank p)) = value 2 (Z.b2z b)) by (destruct b;eval_step E1).
  assert (P:B (id (rank1 p)) b) by (destruct b;eval_step G).
  assert (I:E (keep_bit p 0) = value 1 (Z.b2z b) /\ E (keep_bit p 1) = value 1 (Z.b2z (negb b))).
  { unfold ev,keep_bit,op,node. cbn [evalExpr]. unfold rd in V. rewrite V. destruct b;split;reflexivity. }
  unfold injected. repeat split;apply (ReadRoute.bit_value d st).
  - pose proof (logical d st H _ _ _ b false X (proj1 I) zero_rank) as R0.
    rewrite andb_false_r in R0. exact R0.
  - pose proof (logical d st H _ _ _ (negb b) b Y (proj2 I) P) as R1.
    destruct b;exact R1.
  - exact (logical d st H _ _ _ true true U T F).
Qed.
End Run.
Definition served st after p front complete :=
  flag st (id (accept p)) = true /\ flag after complete = true /\
  (if flag after front then word st (id (keep p)) = 0
   else word st (id (keep p)) = 1 \/ word st (id (keep p)) = 2).
Lemma transfer d st after p front complete :
  observed d st -> p=p0 \/ p=p2 -> table p -> served st after p front complete ->
  flag after complete = true /\ injected st (if flag after front then first p else second p).
Proof.
  intros H X T [A [M B]]. split;[exact M|]. destruct (flag after front).
  - exact (push0 _ _ H _ X T A B).
  - exact (push1 _ _ H _ T A B).
Qed.
Lemma served0 d st after : observed d st -> served st after p0 56645 56672 -> transfer0 st after.
Proof. intros H. exact (transfer _ _ _ p0 56645 56672 H (or_introl eq_refl) valid0). Qed.
Lemma served2 d st after : observed d st -> served st after p2 56729 56756 -> transfer2 st after.
Proof. intros H. exact (transfer _ _ _ p2 56729 56756 H (or_intror eq_refl) valid2). Qed.
End ExMulAccept.
