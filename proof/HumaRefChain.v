From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.
From Huma Require Import HumaRefSupported HumaRefDecl HumaRefSweep.
From Huma Require HumaRefOutputs HumaSettled HumaRefSettled.
Local Opaque assigns vars body internal external RV.generated_inputs.
Lemma input_safe : forallb (fun i => negb (existsb (Nat.eqb (driver_id i)) RV.generated_inputs)) external = true.
Proof. vm_compute. reflexivity. Qed.
Lemma input_not_driven j :
  In j RV.generated_inputs -> j < ports_n -> ~In j (map driver_id assigns).
Proof.
  intros J L. rewrite assigns_split, map_app, (proj2 (consecutive_spec _ _ _ driver_structure)), in_app_iff.
  intros [I|I]; [apply in_seq in I; lia|].
  destruct (proj1 (in_map_iff driver_id external j) I) as [i [E M]]. subst j.
  pose proof (proj1 (forallb_forall _ _) input_safe i M) as A.
  apply negb_true_iff in A.
  assert (existsb (Nat.eqb (driver_id i)) RV.generated_inputs = true).
  { apply existsb_exists. exists (driver_id i). exact (conj J (Nat.eqb_refl _)). }
  pose proof (eq_trans (eq_sym A) H) as D. discriminate.
Qed.

Lemma pass_shape ms xs s :
  forallb supported_drive xs = true -> HMapStrEmpty (fst s) ->
  HMapStrEmpty (fst (sweep RV.generated_decls ms xs s)).
Proof.
  revert s. induction xs as [|i xs IH]; intros s O F; [exact F|].
  apply andb_true_iff in O as [C R]. unfold supported_drive in C.
  destruct (assignment i) as [[j e]|] eqn:E; [|discriminate].
  apply assignment_exact in E. subst i.
  rewrite sweep_cons. apply IH; [exact R|].
  rewrite drive_step. match goal with |- context [match ?q with Some _ => _ | None => _ end] => destruct q end; [|exact F].
  match goal with |- context [match ?q with Sret _ => _ | Fail _ => _ end] => destruct q end; [|exact F].
  apply hmergeR_HMapStrEmpty; [exact F|exact I].
Qed.

Lemma one_round d ms m s t xs ys (ev : IFF -> trsOk IFF) :
  ev = trsVModuleDecl_IFF d fmapEmpty HMapEmpty ms m ->
  (match m with
   | VModuleDeclAnsi _ VParamPortsNil _ items => items_list items
   | _ => [] end) = xs ++ ys ->
  (match m with VModuleDeclAnsi _ VParamPortsNil _ _ => true | _ => false end) = true ->
  forallb bare_decl xs = true ->
  ev s = Sret t ->
  sweep d ms ys (fst s,HMapEmpty) = t.
Proof.
  intros ->. destruct m as [nm ps ports items]. destruct ps; try discriminate.
  intros P _ D Fix. rewrite HumaSettled.module_items_step in Fix.
  pose proof (run_sweep _ _ _ _ _ Fix) as R.
  rewrite P, HumaSettled.sweep_app, (decl_sweep _ _ xs _ D) in R. exact R.
Qed.
Lemma preserve_input children bot st j v :
  HMapStrEmpty (fst bot) -> hfind [HEltVid j] (fst bot) = Some v ->
  ~In j (map driver_id assigns) ->
  chain bot (RV.generated_evaluator children) st ->
  HMapStrEmpty (fst st) /\ hfind [HEltVid j] (fst st) = Some v.
Proof.
  intros B V N C. induction C as [|s t C [F I] E]; [now split|].
  pose proof (one_round RV.generated_decls (RV.child_transitions children) RC.generated_module
    s t vars assigns (RV.generated_evaluator children) (HumaRefSettled.evaluator children)
    HumaRefSettled.layout HumaRefSettled.no_params ref_bare E) as P. subst t.
  split.
  - exact (pass_shape (RV.child_transitions children) assigns (fst s,HMapEmpty) supported_check F).
  - exact (eq_trans (writes_frame (RV.child_transitions children) assigns j (fst s,HMapEmpty) supported_check N F) I).
Qed.
Lemma initial_frame (inputs : State) iv j v :
  In j iv -> HMapStrEmpty inputs -> haccessO inputs j = Some v ->
  HMapStrEmpty (hupds (hfilter iv inputs) HMapEmpty) /\
  hfind [HEltVid j] (hupds (hfilter iv inputs) HMapEmpty) = Some v.
Proof.
  intros J F V. rewrite hupds_empty. split.
  - destruct inputs; try contradiction; exact I.
  - cbn [hfind hmove]. rewrite HumaRefOutputs.filtered_key by exact J. rewrite V. reflexivity.
Qed.
Lemma reference_input children inputs regs s j v :
  RV.generated_sample children inputs regs s ->
  In j RV.generated_inputs -> j < ports_n ->
  HMapStrEmpty inputs -> haccessO inputs j = Some v ->
  hfind [HEltVid j] (fst (RV.sample_state s)) = Some v.
Proof.
  intros H J L F V.
  destruct (initial_frame inputs RV.generated_inputs j v J F V) as [S I].
  exact (proj2 (preserve_input children (hupds (@hfilter HumaWireFrame.native_vids HumaWireFrame.native_vidops RV.generated_inputs inputs) HMapEmpty,HMapEmpty) (RV.sample_state s) j v S I (input_not_driven _ J L) (proj1 (proj1 H)))).
Qed.
