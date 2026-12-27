From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
Import ListNotations.
Local Open Scope Z_scope.
From Huma Require Import HumaWireFrame.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaWires HumaWireEval HumaWireFrame.
From Huma Require Import HumaSweep HumaStoreChecker HumaGprChecker.
Import CheckerWithAction_Circuit.
Local Opaque generated_decls observer_decls.

(* The child can only publish ports in its MTrsOf output list. A syntactic
   connection alone cannot overwrite an assignment driving a child input. *)
Definition destinations (os : list nat) (p : @VNamedPortConn nat) :=
  match p with
  | VNamedPortConnE j (VExprId k) =>
      match find (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j) os with
      | Some _ => [k]
      | None => []
      end
  | _ => []
  end.

Fixpoint port_keys os (ps : @VNamedPortConns nat) :=
  match ps with
  | VNamedPortConnsOne p => destinations os p
  | VNamedPortConnsCons p tail => destinations os p ++ port_keys os tail
  end.

Definition absent (k : nat) (u : State) :=
  HMapStrEmpty u /\ hfind [HEltVid k] u = None.

Lemma absent_merge k u v :
  absent k u -> absent k v -> absent k (hupds u v).
Proof.
  destruct u as [| | |xs], v as [| | |ys]; intros [F U] [G V];
    try contradiction; try (split; [exact I|assumption]).
  split; [exact I|]. cbn [hfind hmove haccessO hupds] in *.
  rewrite <- haccessV_hbinUStr_no_effect.
  - exact U.
  - rewrite <- haccessV_In. destruct (haccessV ys k); congruence.
Qed.

Section ChildFrame.
Variables (d st : State) (os : list nat) (o : State).
Local Notation one_output := (trsVModuleInsMTrsOutput d fmapEmpty HMapEmpty [] st).
Local Notation many_outputs := (trsVModuleInsMTrsOutputs d fmapEmpty HMapEmpty [] st).

Lemma absent_port k p u :
  safe_port internal_start p = true -> ~ In k (destinations os p) ->
  one_output os p o = Sret u -> absent k u.
Proof.
  destruct p as [|j e|]; try discriminate. destruct e; try discriminate.
  cbn [destinations trsVModuleInsMTrsOutput lvposfind]. intros _ K E.
  unfold declfind, ctxfind in E. cbn [hpos] in E.
  destruct (find (@vid_eqb HumaWireFrame.native_vids HumaWireFrame.native_vidops j) os); [|inversion E;split;reflexivity].
  destruct (haccessO d n); [|discriminate].
  cbn [liftToSF hfind hmove haccessO] in E.
  destruct (haccessO o j); inversion E; subst; split; try reflexivity.
  cbn [hfind hmove haccessO haccessV].
  match goal with |- context [if ?b then _ else _] => destruct b eqn:H end; auto.
  apply vid_eqb_eq in H. subst. elim K. now left.
Qed.

Lemma absent_ports k ps u :
  safe_ports internal_start ps = true -> ~ In k (port_keys os ps) ->
  many_outputs os ps o = Sret u -> absent k u.
Proof.
  revert u. induction ps; intros u K N E.
  - eapply absent_port; eassumption.
  - apply andb_true_iff in K as [A B]. cbn [trsVModuleInsMTrsOutputs] in E.
    cbn [port_keys] in N. rewrite in_app_iff in N.
    destruct (one_output _ _ _) eqn:F; [|discriminate].
    destruct (many_outputs _ _ _) eqn:G; [|discriminate].
    inversion E; subst. eapply absent_merge.
    + eapply absent_port; [exact A| |exact F]. tauto.
    + eapply IHps; eauto.
Qed.
End ChildFrame.

Definition child (iid : nat) (ps : @VNamedPortConns nat) : @VModuleItem nat :=
  VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemIns
    (VModuleInsOne 1%nat VParamValueAssignsNil (VHierInsOne iid (VPortConnsNamed ps))))).

Lemma child_outputs children m :
  child_transitions children 1%nat = Sret m ->
  mtrs_output_vids m = RiscvTrans_Verification.generated_outputs.
Proof.
  change (Sret (RiscvTrans_Verification.implementation_transition (module_1 children)) =
          (Sret m : trsOk MTrs) -> mtrs_output_vids m = RiscvTrans_Verification.generated_outputs).
  intros [= <-]. exact (mtrsof_mtrs_output
    (RiscvTrans_Verification.implementation_certificate (module_1 children))).
Qed.

Definition driven ps := port_keys RiscvTrans_Verification.generated_outputs ps.

Lemma instance_frame d children s k iid ps :
  safe_ports internal_start ps = true -> ~ In k (driven ps) ->
  HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (step d (child_transitions children) (child iid ps) s)) =
  hfind [HEltVid k] (fst s).
Proof.
  intros C K F.
  unfold step, child, trsVModuleItem, trsVNonPortModuleItem,
    trsVModuleOrGenerateItem, trsVModuleIns.
  destruct (child_transitions children 1%nat) as [m|] eqn:M; [|reflexivity].
  unfold trsVModuleInsMTrs. unfold driven in K. rewrite <- (child_outputs _ _ M) in K.
  destruct (trsVModuleInsMTrsInputs _ _ _ _ _ _ _) eqn:T; [|reflexivity].
  destruct (liftToSF _ _) eqn:Q; [|reflexivity].
  destruct (trsVModuleInsMTrsOutputs _ _ _ _ _ _ _) as [u|] eqn:W; [|reflexivity].
  destruct (absent_ports d (fst s) _ _ k _ _ C K W) as [B E].
  unfold iffupds. cbn [fst]. now rewrite hmergeR_hfind, E by assumption.
Qed.

Lemma last_frame d children s k xs iid ps :
  forallb (is_tail 0) xs = true ->
  safe_ports internal_start ps = true -> ~ In k (driven ps) ->
  HMapStrEmpty (fst s) ->
  hfind [HEltVid k] (fst (sweep d (child_transitions children) (xs ++ [child iid ps]) s)) =
  hfind [HEltVid k] (fst s).
Proof.
  revert s. induction xs as [|i xs IH]; intros s T C K F.
  - exact (instance_frame d children s k iid ps C K F).
  - apply andb_true_iff in T as [A T].
    destruct (tail_step d (child_transitions children) s 0 i A) as [u [L E]].
    destruct (below_frame 0 u (fst s) k F L (Nat.le_0_l k)) as [Y Z].
    rewrite <- app_comm_cons. unfold sweep at 1. cbn [fold_left].
    refine (eq_trans (IH _ T C K (eq_ind_r HMapStrEmpty Y E)) _).
    exact (eq_trans (f_equal (hfind [HEltVid k]) E) Z).
Qed.
