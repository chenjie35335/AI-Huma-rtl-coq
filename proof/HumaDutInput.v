From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutFrame HumaDutInputDecl HumaDutInputDistinct
  HumaDutInputPass HumaDutInputState.
Module DutInput.
Import InputState.

(* A defined FF guarantees that the start state is a record. This avoids
   assuming a well-formed external map beyond the legal trace predicate. *)
Lemma start_shape rows start :
  unpack_pages cells = Some rows ->
  Forall (DutTrace.defined start) (DutTrace.regs rows) -> HMapStrEmpty start.
Proof.
  intros R S.
  assert (E : row_at cells 846 198 = Some (RV.Eqn 232164 1 true None
    (RV.resize 1 (node 200468)))) by (vm_compute; reflexivity).
  refine (defined_shape _ _ (proj1 (Forall_forall _ _) S _ _)).
  apply filter_In. exact (conj (NS.row_in _ _ _ _ _ R E) eq_refl).
Qed.

Section Trace.
Variables (m : @VModuleDecl Z) (ins outs rows : list RV.equation)
  (start : State) (env : nat -> State) (snapshots : nat -> IFF) (k : nat).
Hypotheses (M : generated_module = Some m) (I : unpack_pages inputs = Some ins)
  (O : unpack_pages outputs = Some outs) (R : unpack_pages cells = Some rows)
  (Legal : DutTrace.prefix m ins outs rows start env snapshots k).
Let d := @declsVModuleDecl SZ_sz_ops RV.ids RV.ops m.
Lemma read_input j : (j <= k)%nat -> forall e, In e ins ->
  Frame.rd d (fst (snapshots j)) (RV.lhs e) = sfind (RV.lhs e) (env j).
Proof.
  intros L e E. pose proof M as Mod. unfold generated_module, packed_circuit in Mod. rewrite I,O in Mod.
  pose proof (in_map RV.lhs _ _ E) as Key.
  pose proof (input_disjoint _ _ _ I R O _ Key) as N.
  destruct Legal as [Init [_ S]].
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  assert (F : forall n, (n < j)%nat -> HMapStrEmpty (snd (snapshots n))).
  { intros n A. pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (S n ltac:(lia))) as H.
    exact (proj1 (InputPass.one_round d _ _ _ _ _ _ (snapshots n) (snapshots n) Mod R W H)). }
  destruct (S j L) as [Env [[[T _] _] _]].
  pose proof (defined_shape _ _ (proj1 (Forall_forall _ _) Env e E)) as G.
  destruct (initial_input (env j) ins rows outs start snapshots j _ (start_shape _ _ R Init) G F Key N)
    as [Flat A].
  pose proof (proj2 (chain_input _ _ _ _ _ m (hupds (hfilter (map RV.lhs ins) (env j)) (DutTrace.state_at rows start snapshots j),HMapEmpty) (snapshots j) _ Mod R W N Flat T)) as B.
  rewrite (Frame.read_eq d _ _ (InputDecl.declared _ _ _ _ _ _ Mod R _ Key)).
  exact (f_equal (fun q => match q with Some v => Sret v | None => Fail TrsUndriven end) (eq_trans B A)).
Qed.
End Trace.

Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  forall m, generated_module = Some m ->
  forall j, (j <= k)%nat -> forall p n e, row_at inputs p n = Some e ->
    Frame.rd (declsVModuleDecl m) (fst (snapshots j)) (RV.lhs e) = sfind (RV.lhs e) (env j).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & S) u U j L p n e E.
  rewrite M in U. injection U as <-.
  exact (read_input _ _ _ _ _ _ _ _ M I O R S j L e (NS.row_in _ _ _ _ _ I E)).
Qed.

Theorem at_edge start env snapshots k :
  DutTrace.legal start env snapshots k ->
  exists d, Frame.observed d (fst (snapshots k)) /\
  (forall p n e, row_at inputs p n = Some e ->
    Frame.rd d (fst (snapshots k)) (RV.lhs e) = sfind (RV.lhs e) (env k)) /\
  (forall p n e, row_at inputs p n = Some e -> DutTrace.defined (env k) e).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & L).
  exists (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m).
  pose proof (proj2 (proj2 L) k (Nat.le_refl k)) as S.
  split.
  - pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
    pose proof (dut_unique _ _ R O) as N.
    assert (W : Forall NS.wf (rows ++ outs)).
    { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
    destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
    pose proof (layout_priority _ _ _ _ M I O R) as K.
    unfold generated_module, packed_circuit in M. rewrite I,O in M.
    pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
    destruct S as [_ [[_ [H _]] _]].
    constructor; try assumption.
    + intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
      split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
    + intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
  - split; intros p n e E.
    + exact (read_input _ _ _ _ _ _ _ _ M I O R L k (Nat.le_refl _) e (NS.row_in _ _ _ _ _ I E)).
    + exact (proj1 (Forall_forall _ _) (proj1 S) _ (NS.row_in _ _ _ _ _ I E)).
Qed.
End DutInput.
Print Assumptions DutInput.at_edge.
