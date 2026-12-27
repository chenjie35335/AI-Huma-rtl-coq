(* Checker.scala:411, CheckerWithAction property 24, Sv32 nut-proof.
   Evaluate the generated monitor's selected expression over arbitrary
   settled samples. The link hypotheses describe the two circuits separately. *)
From Coq Require Import List ZArith NArith Bool.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard.
From Huma Require Import HumaPc LatestVisibleWrite.
Import ListNotations.
#[local] Existing Instance native_vids.
#[local] Existing Instance native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque observer_decls.

Definition pc_bits (n : N) := HMapBits {|zof := Z.of_N n; szof := 32; snof := false|}.
Definition sampled (s : Sample) := fst (sample_state s).
Definition pc_eval (s : Sample) := evalExpr observer_decls fmapEmpty [] (sampled s) HMapEmpty.
Definition npc_guard := VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid) (VExprId w__checkInst_T_4).
Definition npc_rhs := VExprBinOp VBinEq (VExprId w_io_instCommit_npc) (VExprId w_specCore_io_next_pc).
Definition pc_field (s : Sample) (n : nat) (x : N) :=
  sfind n (sampled s) = Sret (pc_bits x).

(* A successful top-level read has a singleton path. Keeping decls
   abstract avoids normalizing the full generated declaration map. *)
Lemma pc_read decls state id v :
  wfind decls [] state HMapEmpty id = Sret v -> sfind id state = Sret v.
Proof.
  unfold wfind, declfind. cbn [hpos]. destruct (haccessO decls id);
  [exact (fun H => H)|discriminate].
Qed.

Lemma compare32 decls state i j x value :
  sfind i state = Sret (pc_bits x) ->
  sfind j state = Sret (pc_bits x) ->
  evalExpr decls fmapEmpty [] state HMapEmpty
    (VExprBinOp VBinEq (VExprId i) (VExprId j)) = Sret value ->
  zof (hbits value) = 1.
Proof.
  intros D S. cbn [evalExpr].
  destruct (wfind decls [] state HMapEmpty i) as [l|] eqn:L; [|discriminate].
  destruct (wfind decls [] state HMapEmpty j) as [r|] eqn:R; [|discriminate].
  apply pc_read in L, R. rewrite D in L. rewrite S in R.
  injection L as <-. injection R as <-. intro H. injection H as <-.
  change (Z.b2z (szEquiv (hbits (pc_bits x)) (hbits (pc_bits x))) = 1).
  unfold szEquiv. now rewrite Z.eqb_refl.
Qed.

Definition npc_enabled s :=
  exists g, pc_eval s npc_guard = Sret g /\ sz_is_zero (hbits g) = false.

Theorem npc_guarded s :
  (npc_enabled s -> exists x,
    pc_field s w_io_instCommit_npc x /\ pc_field s w_specCore_io_next_pc x) ->
  HumaGuarded s 24.
Proof.
  intro E. change (forall guard value, pc_eval s npc_guard = Sret guard ->
    pc_eval s npc_rhs = Sret value -> sz_is_zero (hbits guard) = false ->
    zof (hbits value) = 1).
  intros guard value G V A.
  destruct (E (ex_intro _ guard (conj G A))) as [x [D S]].
  exact (compare32 observer_decls _ _ _ x value D S V).
Qed.

(* The case split must be obtained from a joint history. In particular,
   an interrupted branch does not require a matching BRU completion, and
   a non-taken branch does not require alignment of its unused target. *)
Definition dut_pc (s : Sample) := pc_field s w_io_instCommit_npc.
Definition ref_pc (s : Sample) := pc_field s w_specCore_io_next_pc.
Inductive npc_case (s : Sample) : Prop :=
| FallThrough : forall fl ty epc trap d pc,
    ctl ty = false ->
    dut_pc s (observed fl ty (redirect_pc false false false epc trap pc) d pc) ->
    ref_pc s (add pc 4) -> npc_case s
| Control : forall newer e older cell c pc imm x y npc redirect,
    replay zero_cell transition (newer ++ e :: older) cell ->
    Forall (fun t => diag_port t = None) newer ->
    rst_n e = true -> fire_we e = false -> wb_diag e = Some (bru c pc imm x y) ->
    spec_control c pc imm x y = Some npc ->
    dut_pc s (observed false (itype c) redirect (diag cell) pc) ->
    ref_pc s npc -> npc_case s
| Trap : forall ty epc trap bpc d pc,
    dut_pc s (observed true ty (redirect_pc false false true epc trap bpc) d pc) ->
    ref_pc s trap -> npc_case s
| Return : forall ty mret sret exception epc trap bpc d pc,
    mret || sret = true ->
    dut_pc s (observed true ty (redirect_pc mret sret exception epc trap bpc) d pc) ->
    ref_pc s epc -> npc_case s.

Definition npc_contract s := npc_enabled s -> npc_case s.

Theorem npc_from_contract s : npc_contract s -> HumaGuarded s 24.
Proof.
  intros C. apply npc_guarded. intro A.
  destruct (C A) as [fl ty epc trap d pc H D R
                    |newer e older cell c pc imm x y npc redirect Hist Q E W D B DUT REF
                    |ty epc trap bpc d pc D R
                    |ty mret sret exception epc trap bpc d pc H D R].
  - rewrite npc_seq in D by exact H. exists (add pc 4). exact (conj D R).
  - rewrite (npc_control newer e older cell c pc imm x y npc redirect Hist Q E W D B) in DUT.
    exists npc. exact (conj DUT REF).
  - rewrite npc_trap in D. exists trap. exact (conj D R).
  - rewrite npc_return in D by exact H. exists epc. exact (conj D R).
Qed.
