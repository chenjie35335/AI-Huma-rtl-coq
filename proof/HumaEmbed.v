(* Relate operands separately. The second circuit may implement comparison
   with zero by a logical negation, or remove identical CSR comparators. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Huma Require Import HumaDutTrace HumaNative HumaGuard HumaJoint HumaIdle.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls generated_decls wfind.
Definition check_eval (s : Sample) := evalExpr observer_decls fmapEmpty []
  (fst (sample_state s)) HMapEmpty.
Definition bit_value (v : @State HumaGuard.native_vids) :=
  szNorm (hbits v).
Definition check_operand s e z :=
  exists a, check_eval s e = Sret a /\ bit_value a = z.
Definition firing s g :=
  exists b, check_eval s g = Sret b /\ sz_is_zero (hbits b) = false.

Lemma compared s i g dst a b x y :
  nth_error assertion_body i =
    Some (VStatementCond g (Some (VStatementItemBlockingAssignNormal
      (VExprId dst) (VExprBinOp VBinEq a b))) None) ->
  HumaGuarded s i -> firing s g ->
  check_operand s a x -> check_operand s b y -> x = y.
Proof.
  intros L P [u [G Live]] [v [A <-]] [w [B <-]].
  unfold HumaGuarded in P. rewrite L in P. cbn [guarded_stmt] in P.
  pose (r := HMapBits (binOpFunc VBinEq (hbits v) (hbits w)) : @State HumaGuard.native_vids).
  assert (F : check_eval s (VExprBinOp VBinEq a b) = Sret r).
  { unfold check_eval in *. cbn [evalExpr sfbits]. now rewrite A, B. }
  pose proof (P u r G F Live) as E.
  change (Z.b2z (bit_value v =? bit_value w) = 1) in E.
  apply Z.eqb_eq. destruct (bit_value v =? bit_value w); [reflexivity|discriminate E].
Qed.

Section Physical.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Context (d : @Decls RV.ids) (st : @State RV.ids).
Let eval := evalExpr d fmapEmpty [] st HMapEmpty.
Definition physical_operand e z :=
  exists v, eval e = Sret v /\ szNorm (hbits v) = z.

Inductive matched (x y : Z) : RV.expr -> Prop :=
| EqPins l r : physical_operand l x -> physical_operand r y -> matched x y (test l r)
| ZeroPin l : physical_operand l x -> y = 0 -> matched x y (VExprUniOp VUniNot l).

Lemma matched_value x y e : matched x y e -> x = y -> boundary d st e.
Proof.
  intros [l r [v [A X]] [w [B Y]]|l [v [A X]] Y] E.
  - exists v,w. exact (conj A (conj B (eq_trans X (eq_trans E (eq_sym Y))))).
  - exists v. exact (conj A (eq_trans X (eq_trans E Y))).
Qed.

Definition linked s i g e :=
  DutTrace.signal st g 1 1 ->
  exists guard dst l r x y,
    nth_error assertion_body i =
      Some (VStatementCond guard (Some (VStatementItemBlockingAssignNormal
        (VExprId dst) (VExprBinOp VBinEq l r))) None) /\
    firing s guard /\ check_operand s l x /\ check_operand s r y /\ matched x y e.

Definition port_binding s i :=
  match pin_pair i with
  | Some (_,_,k,g,_,e) => wfind d [] st HMapEmpty k = sfind k st /\ linked s i g e
  | None => False
  end.

Lemma transfer s i : port_binding s i -> HumaGuarded s i -> port_observation d st i.
Proof.
  unfold port_binding, port_observation. destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|].
  - intros [R L] P. split; [exact R|]. intro A.
    destruct (L A) as (guard & dst & l & r & x & y & I & F & X & Y & M).
    exact (matched_value x y e M (compared _ _ _ _ _ _ _ _ I P F X Y)).
  - contradiction.
Qed.
End Physical.

Theorem joined_priority d st children inputs registers s :
  connects d st cells -> connects d st outputs ->
  generated_sample children inputs registers s ->
  (reporting s -> LaneContract s) ->
  forall i, (17 <= i <= 70)%nat -> port_binding d st s i ->
    Forall (DutTrace.guarded st) (nth i checker_ports []).
Proof.
  intros C O Run Active i L B.
  apply (priority_ports d st i C O L).
  apply (transfer d st s i B).
  assert (Lt : (i < 71)%nat) by lia.
  destruct (sample_cases _ _ _ _ Run) as [P|Idle].
  - exact (lane_guards _ _ _ _ Run (Active P) i Lt).
  - exact (Idle i Lt).
Qed.
Print Assumptions joined_priority.

From Huma Require Import HumaNativeSweep HumaDutUnique.
From Huma Require HumaDutDecl.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Opaque cells outputs inputs HumaCircuit.generated_module unpack_pages declsVModuleDecl.
Definition aligned_pins d st s i :=
  match pin_pair i with
  | Some (_,_,_,g,_,e) => linked d st s i g e
  | None => False
  end.
Local Transparent wfind.
Lemma layout_binding d st s i :
  NS.layout d i -> aligned_pins d st s i -> port_binding d st s i.
Proof.
  unfold NS.layout, aligned_pins, port_binding.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|]; [|contradiction].
  intros [[t E] _] H. split; [|exact H].
  unfold wfind, declfind. cbn [hpos]. rewrite E. reflexivity.
Qed.

(* Each successful physical comparison is propagated by the module fixed
   point. No combinational equality is assumed for either page collection. *)
Theorem trace_priority start env snapshots k :
  DutTrace.legal start env snapshots k ->
  forall children ci cr s, generated_sample children ci cr s ->
  (reporting s -> LaneContract s) ->
  forall i, (17 <= i <= 70)%nat ->
  (forall m, HumaCircuit.generated_module = Some m ->
    aligned_pins (declsVModuleDecl m) (fst (snapshots k)) s i) ->
  Forall (DutTrace.guarded (fst (snapshots k))) (nth i checker_ports []).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & _ & _ & Sample)
    children ci cr s Run Active i L A.
  pose proof (HumaDutDecl.layout_priority m ins outs rows M I O R) as Layout.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Sample k (Nat.le_refl k))) as Fix.
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  apply (NS.observed _ _ _ C Y L (Layout i L)).
  apply (transfer _ _ _ _ (layout_binding _ _ _ _ (Layout i L) (A m M))).
  assert (Lt : (i < 71)%nat) by lia.
  destruct (sample_cases _ _ _ _ Run) as [P|Idle].
  - exact (lane_guards _ _ _ _ Run (Active P) i Lt).
  - exact (Idle i Lt).
Qed.
Print Assumptions trace_priority.

From Huma Require HumaDutGuard.
(* Sampling the standalone checker is needed only on physically enabled
   lanes. Three immutable identification registers share a literal
   comparison in the flattened circuit and need no reference sample. *)
Definition fixed_id (i : nat) := (29 <= i <= 31)%nat.
Theorem identity_ports start env snapshots k i :
  DutTrace.legal start env snapshots k -> fixed_id i ->
  Forall (DutTrace.guarded (fst (snapshots k))) (nth i checker_ports []).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & _ & _ & Sample) L.
  unfold fixed_id in L.
  pose proof (HumaDutDecl.layout_priority m ins outs rows M I O R i ltac:(lia)) as Layout.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Sample k (Nat.le_refl k))) as Fix.
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  apply (NS.observed _ _ i C Y ltac:(lia) Layout).
  assert (i = 29%nat \/ i = 30%nat \/ i = 31%nat) as [-> | [-> | ->]] by lia;
    cbn [NS.layout port_observation pin_pair] in *;
    destruct Layout as [[v V] _]. all: split;
    [ unfold wfind, declfind; cbn [hpos]; rewrite V; reflexivity
    | intro; unfold boundary, test, same;
      eexists; eexists; split; [reflexivity|split; reflexivity] ].
Qed.
Theorem priority_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (HumaDutGuard.PhysicalGuard.active (fst (snapshots k)) ->
    exists children ci cr s, generated_sample children ci cr s /\
    (reporting s -> LaneContract s) /\
    forall i, (17 <= i <= 70)%nat -> ~fixed_id i ->
    forall m, HumaCircuit.generated_module = Some m ->
      aligned_pins (declsVModuleDecl m) (fst (snapshots k)) s i) ->
  forall i, (17 <= i <= 70)%nat ->
    Forall (DutTrace.guarded (fst (snapshots k))) (nth i checker_ports []).
Proof.
  intros Legal Bind i L.
  destruct (le_dec 29 i), (le_dec i 31);
    try (apply identity_ports with (start:=start) (env:=env); [exact Legal|unfold fixed_id;lia]).
  all: assert (D : ~fixed_id i) by (unfold fixed_id;lia);
    apply Forall_forall; intros p P A;
    assert (T : In p (List.concat checker_ports))
      by (apply in_concat; exists (nth i checker_ports []); split; [apply nth_In; change (i < 71)%nat; lia|exact P]);
    pose proof (proj1 (Forall_forall _ _) (HumaDutGuard.PhysicalGuard.on_trace _ _ _ _ Legal) p T A) as Act;
    destruct (Bind Act) as (ch & ci & cr & s & Run & Inv & Pins);
    exact (proj1 (Forall_forall _ _) (trace_priority _ _ _ _ Legal _ _ _ _ Run Inv i L (Pins i L D)) p P A).
Qed.
Print Assumptions priority_trace.
