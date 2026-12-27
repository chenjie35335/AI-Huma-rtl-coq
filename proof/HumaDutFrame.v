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

Module Frame.
Record observed (d st : State) : Prop := {
  drive : NS.drivers d st cells;
  expose : NS.drivers d st outputs;
  lookup : forall p n e, row_at cells p n = Some e ->
    NS.declared d (RV.lhs e) /\ DutTrace.defined st e;
  output_decl : forall p n e, row_at outputs p n = Some e -> NS.declared d (RV.lhs e);
  layout : forall i, (17 <= i <= 70)%nat -> NS.layout d i
}.
Theorem at_edge start env snapshots k :
  DutTrace.legal start env snapshots k -> exists d, observed d (fst (snapshots k)).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
  pose proof (Sample k (Nat.le_refl k)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  pose proof (layout_priority _ _ _ _ M I O R) as L.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  exists (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m). constructor; try assumption.
  - intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
    split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
  - intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
Qed.
Definition bits w x := HMapBits (Build_SZ x w false) : State.
Definition assignment k w e := RV.Eqn k w false None (RV.resize w e).
Definition located p n k w :=
  match row_at cells p n with
  | Some (RV.Eqn j u _ None _) => j = k /\ u = w
  | _ => False end.
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Definition rd := wfind d [] st HMapEmpty.
Definition ev := evalExpr d fmapEmpty [] st HMapEmpty.
Lemma read_eq k : NS.declared d k -> rd k = sfind k st.
Proof. intros [t E]. unfold rd,wfind,declfind. cbn [hpos]. now rewrite E. Qed.
Lemma typed p n k w : located p n k w ->
  rd k = sfind k st /\ exists x, DutTrace.signal st k w x.
Proof.
  unfold located. destruct (row_at cells p n) as [[j u c a e]|] eqn:E; [|contradiction].
  destruct a; [contradiction|]. intros [-> ->].
  destruct (lookup _ _ H _ _ _ E) as [A B]. split; [apply read_eq;exact A|exact B].
Qed.
Lemma read_at k w p n x :
  located p n k w -> DutTrace.signal st k w x -> rd k = Sret (bits w x).
Proof. intros L [_ E]. now rewrite (proj1 (typed _ _ _ _ L)). Qed.
Lemma compute k w p n e x :
  row_at cells p n = Some (assignment k w e) ->
  ev (RV.resize w e) = Sret (bits w x) -> rd k = Sret (bits w x).
Proof.
  intros R E. pose proof (proj1 (lookup _ _ H _ _ _ R)) as D.
  rewrite (read_eq k D). exact (NS.driver_value _ _ _ _ _ _ _ (drive _ _ H) R eq_refl D E).
Qed.
Definition target i :=
  match pin_pair i with
  | Some (_,_,_,g,_,e) => DutTrace.signal st g 1 1 -> boundary d st e
  | _ => False end.
Lemma pass i : (17 <= i <= 70)%nat -> target i ->
  Forall (DutTrace.guarded st) (nth i checker_ports []).
Proof.
  intro L. pose proof (layout _ _ H i L) as K.
  intro T. apply (NS.observed _ _ i (drive _ _ H) (expose _ _ H) L K).
  unfold NS.layout, target, port_observation in *.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|]; [|contradiction].
  exact (conj (read_eq _ (proj1 K)) T).
Qed.
End Run.
End Frame.
