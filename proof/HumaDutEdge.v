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
Local Opaque inputs cells outputs declsVModuleDecl.
From Huma Require Import HumaDutInputPass HumaDutInputState HumaDutInput HumaDutFrame.
From Huma Require Import HumaDutEdgeState HumaDutEdgePass.
Module DutEdge.
Import InputState EdgeState.
(* Every emitted RHS terminates in RV.resize, a binary bit-vector
   operation. Thus a successful evaluation is necessarily a bit-vector. *)
Definition resized e := exists x, RV.rhs e = RV.resize (RV.width e) x.
Lemma token_resized c m n s t : Forall resized (snd s) -> RV.token c m n s = Some t ->
  Forall resized (snd t).
Proof.
  destruct s as [es rows]. intros W E. unfold RV.token in E.
  repeat match type of E with
  | context [match ?q with _ => _ end] => destruct q; try discriminate
  end; inversion E; subst; cbn [snd] in *; try exact W;
    constructor. all: try exact W. all: unfold resized; eexists; reflexivity.
Qed.
Lemma scan_resized p fuel i m n s xs :
  Forall resized (snd s) -> RV.scan p fuel i m n s = Some xs -> Forall resized xs.
Proof.
  revert i m n s. induction fuel as [|f IH]; intros i m n s W E.
  - destruct s as [[|a es] rows]; inversion E; subst.
    rewrite rev_append_rev, app_nil_r. now apply Forall_rev.
  - cbn [RV.scan] in E.
    do 3 (match type of E with
    | context [if ?b then _ else _] => destruct b; [eapply IH; [exact W|exact E]|]
    end).
    destruct (RV.token _ _ _ _) eqn:T; [|discriminate].
    eapply IH; [eapply token_resized; [exact W|exact T]|exact E].
Qed.
Lemma pages_resized ps xs : unpack_pages ps = Some xs -> Forall resized xs.
Proof.
  unfold unpack_pages. revert xs. induction ps as [|p ps IH]; intros xs E.
  - inversion E; constructor.
  - cbn [fold_right] in E. destruct (RV.decode p) eqn:D; [|discriminate].
    destruct (fold_right _ _ ps); [|discriminate]. inversion E; subst.
    apply Forall_app. split; [eapply scan_resized; [|exact D]; constructor|now apply IH].
Qed.
Local Opaque unpack_pages.
Lemma value_bits d s e v : resized e -> NS.rhs d s e = Sret v -> exists b, v = HMapBits b.
Proof.
  intros [x E]. unfold NS.rhs. rewrite E. unfold RV.resize. cbn [evalExpr sfbits].
  repeat match goal with
  | |- (match ?q with _ => _ end) = _ -> _ => destruct q; try discriminate
  end. intros [= <-]. eexists; reflexivity.
Qed.
Lemma env_shape ins st :
  unpack_pages inputs = Some ins -> Forall (DutTrace.defined st) ins -> HMapStrEmpty st.
Proof.
  intros I S. assert (E : row_at inputs 0 19 =
    Some (RV.Eqn 20 3 false None (RV.resize 3 (RV.lit 1 0)))) by (vm_compute;reflexivity).
  exact (defined_shape _ _ (proj1 (Forall_forall _ _) S _ (NS.row_in _ _ _ _ _ I E))).
Qed.

Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  forall m, generated_module = Some m ->
  forall p n e, row_at cells p n = Some e ->
  RV.clocked e = true -> RV.address e = None ->
  forall v, NS.rhs (declsVModuleDecl m) (fst (snapshots j)) e = Sret v ->
  sfind (RV.lhs e) (fst (snapshots (S j))) = Sret v.
Proof.
  intros (m & ins & outs & rows & M & I & O & R & Init & _ & Samples) m' M' p n e Row C A v H.
  rewrite M in M'. injection M' as <-.
  pose proof (NS.row_in _ _ _ _ _ R Row) as InRow.
  destruct (value_bits _ _ _ _ (proj1 (Forall_forall _ _) (pages_resized _ _ R) e InRow) H) as [b ->].
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  pose proof (dut_unique _ _ R O) as N.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R e (or_introl InRow)) as D.
  assert (F : forall i, (i <= S j)%nat -> HMapStrEmpty (snd (snapshots i))).
  { intros i L. pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Samples i L)) as Fix.
    exact (proj1 (InputPass.one_round (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m) _ _ _ _ _ _
      (snapshots i) (snapshots i) M R W Fix)). }
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ (Samples j ltac:(lia))) as Fix.
  pose proof (EdgePass.scalar_fixed _ _ _ _ _ _ _ _ _ _ M R W N Fix InRow D C A H) as U.
  destruct (state_filtered rows start snapshots j (DutInput.start_shape _ _ R Init)
    ltac:(intros; apply F;lia)) as [a [B E]].
  assert (FS : HMapStrEmpty (DutTrace.state_at rows start snapshots j)).
  { rewrite E. now apply filtered_shape. }
  pose proof (overwrite _ _ _ _ FS (F j ltac:(lia)) U) as Y.
  assert (K : In (RV.lhs e) (map RV.lhs (DutTrace.regs rows))).
  { apply in_map. apply filter_In. auto. }
  pose proof (filtered_some _ _ _ _ K Y) as V.
  assert (Next : HMapStrEmpty (DutTrace.state_at rows start snapshots (S j))).
  { apply filtered_shape. apply combined_shape; [exact FS|apply F;lia]. }
  destruct (Samples (S j) (Nat.le_refl _)) as [En [[[T _] _] _]].
  pose proof (filtered_shape (env (S j)) (map RV.lhs ins) (env_shape _ _ I En)) as G.
  pose proof (overwrite _ _ _ _ G Next V) as Loaded.
  pose proof (proj2 (chain_register _ _ _ _ _ m
    (hupds (hfilter (map RV.lhs ins) (env (S j))) (DutTrace.state_at rows start snapshots (S j)),HMapEmpty)
    (snapshots (S j)) e M R W N InRow C (combined_shape _ _ G Next) T)) as Read.
  exact (f_equal (fun q => match q with Some x => Sret x | None => Fail TrsUndriven end)
      (eq_trans Read Loaded)).
Qed.

Lemma previous start env snapshots j :
  DutTrace.legal start env snapshots (S j) -> DutTrace.legal start env snapshots j.
Proof.
  intros (m & ins & outs & rows & M & I & O & R & A & B & L).
  exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R (conj A (conj B _)))))). intros k K. apply L. lia.
Qed.
Definition updates d st next :=
  forall p n e, row_at cells p n = Some e -> RV.clocked e = true -> RV.address e = None ->
  forall v, NS.rhs d st e = Sret v -> sfind (RV.lhs e) next = Sret v.
Theorem at_edge start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  exists d, Frame.observed d (fst (snapshots j)) /\
    updates d (fst (snapshots j)) (fst (snapshots (S j))).
Proof.
  intro Legal. destruct (previous _ _ _ _ Legal) as (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
  exists (@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m). split.
  2: exact (on_trace _ _ _ _ Legal m M).
  pose proof (Sample j (Nat.le_refl j)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  pose proof (layout_priority _ _ _ _ M I O R) as K.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  constructor; try assumption.
  - intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
    split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
  - intros p n e A. exact (Dom e (or_intror (NS.row_in _ _ _ _ _ O A))).
Qed.
End DutEdge.
Print Assumptions DutEdge.on_trace.
