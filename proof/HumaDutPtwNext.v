From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require HumaWalkChecker HumaWalkPte HumaPtw.
From HumaPtw Require Verification.
Import LoadLogic.
Module PtwNext.
Definition raw (st:State) := word st 280994.
Definition top (st:State) := flag st 177481.
Definition hit (st:State) := flag st 177479.
Definition pointer (st:State) := flag st 328474.
Definition go (st:State) := flag st 177502.
Definition field i := tap_expr 1 (Tap 280994 32 (Some i) 358 491).
Section Gates.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E e b := (ev d st e = value 1 (Z.b2z b)).
Lemma raw_size : 0 <= raw st < 2^32.
Proof.
  destruct (typed _ _ H 358 491 280994 32 ltac:(vm_compute;auto)) as [_ [v [R S]]].
  unfold raw, word. rewrite S. exact R.
Qed.
Lemma read_field i : 0 <= i < 32 -> E (field i) (Z.testbit (raw st) i).
Proof.
  intro I. unfold field. rewrite (RobFlags.bit_at d st H).
  - change (value 1 (Z.b2z (bitSlice (raw st) i (i+1) =? 1)) = value 1 (Z.b2z (Z.testbit (raw st) i))).
    rewrite Reclaim.extract by lia. reflexivity.
  - split; [vm_compute;auto | cbn;lia].
Qed.
Lemma invert k p n e b :
  row_at cells p n = Some (assignment k 1 (VExprUniOp VUniNot e)) ->
  E e b -> B k (negb b).
Proof.
  intros T V. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite V. destruct b;reflexivity.
Qed.
Lemma land k p n a b x y :
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinLAnd a b)) ->
  E a x -> E b y -> B k (x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma lor k p n a b x y :
  row_at cells p n = Some (assignment k 1 (VExprBinOp VBinLOr a b)) ->
  E a x -> E b y -> B k (x || y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Definition bad := negb (Z.testbit (raw st) 0) ||
  (negb (Z.testbit (raw st) 1) && Z.testbit (raw st) 2).
Definition enc := Z.testbit (raw st) 1 || Z.testbit (raw st) 3.
Lemma controls : B 177486 bad /\ B 177487 enc.
Proof.
  pose proof (read_field 0 ltac:(lia)) as V.
  pose proof (read_field 1 ltac:(lia)) as R.
  pose proof (read_field 2 ltac:(lia)) as W.
  pose proof (read_field 3 ltac:(lia)) as X.
  pose proof (invert 177482 359 574 _ _ ltac:(vm_compute;reflexivity) V) as A.
  pose proof (invert 177483 359 575 _ _ ltac:(vm_compute;reflexivity) R) as C.
  pose proof (land 177484 360 327 (node 177483) _ _ _ ltac:(vm_compute;reflexivity) C W) as D.
  pose proof (lor 177485 364 278 (node 177482) (node 177484) _ _
    ltac:(vm_compute;reflexivity) A D) as F.
  split; [| exact (lor 177487 359 576 _ _ _ _ ltac:(vm_compute;reflexivity) R X)].
  pose proof (lor 177486 377 9 (node 177485) (RV.lit 1 0) bad false
    ltac:(vm_compute;reflexivity) F eq_refl) as K. now rewrite orb_false_r in K.
Qed.

(* Slang inserted unconstrained values on branches that are discarded.
   These proof steps require only the existence of the corresponding input,
   irrespective of its value. *)
Lemma pass k p n q f a i j b :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node f) (node a))) ->
  input_at f i j -> B q false -> B a b -> B k b.
Proof.
  intros T I Q A. destruct (U _ _ _ I) as [v V].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in Q,A.
  unfold rd in V. rewrite Q,V,A. destruct b;reflexivity.
Qed.
Lemma pointer_equation :
  B 328474 (top st && HumaWalkChecker.dut_descend (raw st)).
Proof.
  destruct controls as [A C].
  pose proof (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto)) as T.
  assert (L : B 328460 (top st)).
  { apply (compute _ _ H 328460 1 811 429
      (VExprCond (node 177481) (RV.lit 1 1) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in T.
    rewrite T. unfold top. destruct (flag st 177481);reflexivity. }
  assert (D : HumaWalkChecker.dut_descend (raw st) = negb bad && negb enc).
  { unfold HumaWalkChecker.dut_descend,bad,enc.
    destruct (Z.testbit (raw st) 0), (Z.testbit (raw st) 1),
      (Z.testbit (raw st) 2), (Z.testbit (raw st) 3);reflexivity. }
  rewrite D. destruct bad.
  - rewrite andb_false_l,andb_false_r.
    pose proof (tap_bit _ _ H 328471 815 337 ltac:(vm_compute;auto)) as X.
    exact (gate_drop _ _ H 328474 815 635 177486 328471 _ _
      ltac:(vm_compute;reflexivity) A X).
  - pose proof (pass 328462 812 701 177486 381099 328461 8 503 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A
      (tap_bit _ _ H 328461 812 400 ltac:(vm_compute;auto))) as K.
    assert (M : B 328470 (negb enc && top st)).
    { destruct enc.
      - exact (gate_drop _ _ H 328470 814 195 177487 328462 _ _
          ltac:(vm_compute;reflexivity) C K).
      - pose proof (pass 328461 812 400 177487 381098 328460 8 502 _
          ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) C L) as Y.
        pose proof (pass 328462 812 701 177486 381099 328461 8 503 _
          ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A Y) as Z.
        exact (gate_drop _ _ H 328470 814 195 177487 328462 _ _
          ltac:(vm_compute;reflexivity) C Z). }
    pose proof (pass 328471 815 337 177486 381104 328470 8 508 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A M) as N.
    cbn [negb andb]. rewrite andb_comm.
    exact (gate_drop _ _ H 328474 815 635 177486 328471 _ _
      ltac:(vm_compute;reflexivity) A N).
Qed.
End Gates.

Theorem decision d st : observed d st -> routed d st ->
  pointer st = (top st && HumaWalkChecker.dut_descend (raw st)) /\
  go st = (hit st && pointer st).
Proof.
  intros H U. split.
  - exact (ReadRoute.bit_value d st _ _ (pointer_equation _ _ H U)).
  - apply (ReadRoute.bit_value d st). exact (land d st H 177502 816 220
      (node 177479) (node 328474) (hit st) (pointer st) ltac:(vm_compute;reflexivity)
      (tap_bit _ _ H 177479 812 389 ltac:(vm_compute;auto))
      (tap_bit _ _ H 328474 815 635 ltac:(vm_compute;auto))).
Qed.

(* Extract the isolated classifier cycle for the very same raw PTE seen
   at the SoC event input. In particular an invalid or leaf encoding can
   never trigger the second walk, even with arbitrary Yosys fill values. *)
#[local] Existing Instance CircuitNotation.generated_vids.
#[local] Existing Instance CircuitNotation.generated_vidops.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  (go st = (hit st && (top st && HumaWalkChecker.dut_descend (raw st)))) /\
  (top st = true ->
   exists snap, Verification.generated_cycle (HumaPtw.stim (raw st) true) HMapEmpty snap /\
   sfind CircuitNotation.SignalIds.pointer (fst snap) = Sret (HumaPtw.flag (pointer st)) /\
   sfind CircuitNotation.SignalIds.ppn (fst snap) = Sret (HumaPtw.vector (raw st / 2^10 mod 2^20) 20)).
Proof.
  intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
  destruct (decision _ _ H U) as [P G]. split; [now rewrite G,P|].
  intro T. rewrite P,T. cbn [andb].
  pose proof (raw_size _ _ H) as R.
  destruct (HumaPtw.pte_all_inputs (raw st) true R) as [snap [C _]].
  exists snap. split; [exact C|exact (HumaWalkPte.classifier_cycle _ _ R C)].
Qed.
End PtwNext.
