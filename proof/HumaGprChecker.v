(* Checker.scala:447,449-451.  Use the circuit's own 32-way next-reg mux,
   commit exception mask and action guards. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaGpr.
Import ListNotations CheckerWithAction_Circuit.
Local Open Scope Z_scope.
#[local] Existing Instance native_vids.
#[local] Existing Instance native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls.

Fixpoint net_at (n : nat) (xs : @VModuleItems nat) : option (nat * @VExpr nat) :=
  match n, xs with
  | O, VModuleItemsOne i | O, VModuleItemsCons i _ =>
    match i with
    | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
         (VModuleCommonItemContAssign (VContAssignNet (VAssignsOne (VAssignO (VExprId x) e)))))) =>
        Some (x,e)
    | _ => None
    end
  | S k, VModuleItemsCons _ ys => net_at k ys
  | _, _ => None
  end.
Definition word v width : trsOk State := Sret (HMapBits (Build_SZ v width false)).
Definition flag b := word (Z.b2z b) 1.
Section WB.
Context (s : Sample).
Let rd := wfind observer_decls [] (fst (sample_state s)) HMapEmpty.
Let ev := evalExpr observer_decls fmapEmpty [] (fst (sample_state s)) HMapEmpty.
Definition wb_settled :=
  forall n x e, net_at n items_10 = Some (x,e) ->
       ((15 <= n <= 48)%nat \/ n = 63%nat) -> rd x = ev e.
Hypothesis Settled : wb_settled.
Definition next_wire i := N.to_nat (843 + N.of_nat i).
Definition mux_wire i := N.to_nat (1029 + N.of_nat i).
Definition mux_step i : @VExpr nat :=
  match i with
  | O => VExprId (next_wire O)
  | S k =>
    VExprCond (VExprBinOp VBinEq (VExprPriLiteral (VIntegralHex (Some 5) (Z.of_nat i)))
                  (VExprId w_specCore_io_commit_rdAddr))
              (VExprId (next_wire i)) (VExprId (mux_wire k))
  end.
Lemma mux_binding i : (i < 32)%nat ->
  net_at (17+i) items_10 = Some (mux_wire i, mux_step i).
Proof.
  do 32 (destruct i; [intros; reflexivity|]). lia.
Qed.

Variable addr : nat.
Variable regs : nat -> Z.
Hypothesis Range : (addr < 32)%nat.
Hypothesis Address : rd w_specCore_io_commit_rdAddr = word (Z.of_nat addr) 5.
Hypothesis Data : forall i, (i < 32)%nat -> rd (next_wire i) = word (regs i) 32.
Lemma mux_prefix i :
  (i < 32)%nat ->
  rd (mux_wire i) = word (regs (if Nat.leb addr i then addr else O)) 32.
Proof.
  induction i as [|i IH]; intros R.
  - rewrite (Settled _ _ _ (mux_binding O R) ltac:(lia)).
    change (rd (next_wire 0) = word (regs (if Nat.leb addr 0 then addr else O)) 32). rewrite Data by lia.
    destruct addr; reflexivity.
  - rewrite (Settled _ _ _ (mux_binding (S i) R) ltac:(lia)).
    unfold ev. cbn [mux_step evalExpr]. fold rd.
    rewrite Address, Data, IH by lia.
    cbv [word hbits sfbits evalPriLiteral binOpFunc SZ_sz_ops sz_is_zero sz_b_eq szBEq szEquiv szIsZero szNorm szNormZ zof snof szof].
    rewrite (Z.mod_small (Z.of_nat (S i))) by lia.
    rewrite (Z.mod_small (Z.of_nat addr)) by lia.
    destruct (Z.of_nat (S i) =? Z.of_nat addr) eqn:E.
    + apply Z.eqb_eq in E. apply Nat2Z.inj in E. subst addr.
      rewrite Nat.leb_refl. reflexivity.
    + apply Z.eqb_neq in E.
      assert ((addr <=? S i)%nat = (addr <=? i)%nat) as ->.
      { apply Bool.eq_true_iff_eq. rewrite !Nat.leb_le. lia. }
      reflexivity.
Qed.

Lemma mux_result : rd w__GEN_159 = word (regs addr) 32.
Proof.
  pose proof (mux_prefix 31%nat ltac:(lia)) as M.
  rewrite (proj2 (Nat.leb_le addr 31) ltac:(lia)) in M. exact M.
Qed.

Ltac use_net n :=
  let m := eval cbn [net_at items_10 CheckerWithAction_Circuit.sv_expr_id] in (net_at n items_10) in
  lazymatch m with
  | Some (?x,?e) =>
      rewrite (Settled n x e eq_refl ltac:(lia));
      unfold ev; cbn [evalExpr CheckerWithAction_Circuit.sv_expr_id]; fold rd
  end.

Variable fault : bool.
Hypothesis Exception : rd w_specCore_io_commit_exception = flag fault.
Definition writes := negb fault && negb (Nat.eqb addr 0).
Lemma spec_enable : rd w_specWrite = flag writes.
Proof.
  use_net 16%nat. rewrite Address, Exception.
  cbv [word flag hbits sfbits evalPriLiteral binOpFunc SZ_sz_ops sz_b_neq szBNEq szEquiv szNorm szNormZ zof snof szof].
  rewrite (Z.mod_small (Z.of_nat addr)) by lia.
  change (0 mod 2^5) with 0.
  replace (Z.of_nat addr =? 0) with (Nat.eqb addr 0) by
      (apply Bool.eq_true_iff_eq; rewrite Nat.eqb_eq, Z.eqb_eq; lia).
  unfold writes. destruct fault, (Nat.eqb addr 0); reflexivity.
Qed.

Variable live running : bool.
Hypothesis Live : rd w_io_instCommit_valid = flag live.
Hypothesis Running : rd w__checkInst_T_4 = flag running.
Lemma active_enable : rd w__GEN_262 = flag (live && writes).
Proof.
  use_net 63%nat. rewrite Live, spec_enable.
  destruct live, writes; reflexivity.
Qed.

Variable irq : bool.
Variable slot_in : slot.
Variable post : bank.
Definition dut_addr := (areg slot_in mod 32)%N.
Definition dut_data := read_tag post (preg slot_in).
Hypothesis Wen : rd w_io_writeback_rdWen = flag (monitor_we irq slot_in).
Hypothesis DutA : rd w_io_writeback_rdAddr = word (Z.of_N dut_addr) 5.
Hypothesis DutD : rd w_io_writeback_rdData = word (Z.of_N dut_data) 32.
Lemma dut_enable : rd w_dutWrite = flag (monitor_we irq slot_in).
Proof.
  use_net 15%nat. rewrite Wen, DutA.
  cbv [word flag hbits sfbits evalPriLiteral binOpFunc SZ_sz_ops sz_b_neq szBNEq szEquiv szNorm szNormZ zof snof szof].
  destruct (monitor_we irq slot_in) eqn:E.
  - unfold monitor_we in E. rewrite !andb_true_iff, negb_true_iff, N.eqb_neq, N.ltb_lt in E.
    unfold dut_addr. rewrite N.mod_small by tauto. rewrite Z.mod_small by lia.
    change (0 mod 2^5) with 0.
    assert ((Z.of_N (areg slot_in) =? 0) = false) as -> by (apply Z.eqb_neq; lia).
    reflexivity.
  - destruct (Z.of_N dut_addr mod 2 ^ 5 =? 0 mod 2 ^ 5); reflexivity.
Qed.

Definition guarded_eq (guard : @VExpr nat) x y :=
  forall g v, ev guard = Sret g -> ev (VExprBinOp VBinEq (VExprId x) (VExprId y)) = Sret v ->
     sz_is_zero (hbits g) = false -> zof (hbits v) = 1.

Lemma guarded_eq_intro guard x y b z w :
  ev guard = flag b ->
  (b = true -> rd x = word z w /\ rd y = word z w) ->
  guarded_eq guard x y.
Proof.
  intros H E g v G V On. rewrite H in G. injection G as <-.
  destruct b; [|discriminate].
  destruct (E eq_refl) as [X Y]. unfold ev in V. cbn [evalExpr] in V. fold rd in V.
  rewrite X, Y in V. injection V as <-.
  change (Z.b2z (z mod 2^w =? z mod 2^w) = 1). rewrite Z.eqb_refl. reflexivity.
Qed.

Definition both x y : @VExpr nat := VExprBinOp VBinBAnd (VExprId x) (VExprId y).
Lemma wb67 : (live = true -> running = true -> monitor_we irq slot_in = writes) ->
  HumaGuarded s 67.
Proof.
  intro E.
  change (guarded_eq (both w_io_instCommit_valid w__checkInst_T_4) w_dutWrite w_specWrite).
  apply (guarded_eq_intro _ _ _ (live && running) (Z.b2z writes) 1).
  - unfold ev,both. cbn [evalExpr]. fold rd. rewrite Live, Running.
    destruct live,running; reflexivity.
  - rewrite andb_true_iff. intros [L R]. rewrite dut_enable, spec_enable, (E L R). split; reflexivity.
Qed.

Definition writing := live && writes && running.

Lemma wb68 : (writing = true -> Z.of_N dut_addr = Z.of_nat addr) ->
  HumaGuarded s 68.
Proof.
  intro A. change (guarded_eq
    (VExprBinOp VBinBAnd (both w_io_instCommit_valid w_specWrite) (VExprId w__checkInst_T_4))
    w_io_writeback_rdAddr w_specCore_io_commit_rdAddr).
  apply (guarded_eq_intro _ _ _ writing (Z.of_nat addr) 5).
  - unfold ev,both. cbn [evalExpr]. fold rd. rewrite Live, spec_enable, Running.
    unfold writing. destruct live, writes, running; reflexivity.
  - intros W. rewrite DutA, A by exact W. split; [reflexivity|exact Address].
Qed.

Lemma wb_data x :
  (writing = true -> rd x = word (Z.of_N dut_data) 32) ->
  guarded_eq (both w__GEN_262 w__checkInst_T_4) w_io_writeback_rdData x.
Proof.
  intro V. apply (guarded_eq_intro _ _ _ writing (Z.of_N dut_data) 32).
  - unfold ev,both. cbn [evalExpr]. fold rd. rewrite active_enable, Running.
    unfold writing. destruct live, writes, running; reflexivity.
  - intro W. split; [exact DutD|now apply V].
Qed.

(* No data-path premises when both sides suppress the write.  In particular
   this branch does not require defined next-reg pins or a PRF value. *)
Theorem nonwriter_guards i :
  monitor_we irq slot_in = false -> writes = false ->
  (67 <= i <= 70)%nat -> HumaGuarded s i.
Proof.
  intros D F I.
  assert (Off : writing = false) by (unfold writing; now rewrite F, andb_false_r).
  assert (i = 67%nat \/ i = 68%nat \/ i = 69%nat \/ i = 70%nat) by lia.
  destruct H as [-> | [-> | [-> | ->]]].
  - apply wb67. intros. now rewrite D, F.
  - apply wb68. rewrite Off. intro Bad. discriminate Bad.
  - apply (guarded_eq_intro (both w__GEN_262 w__checkInst_T_4)
          w_io_writeback_rdData w_specCore_io_commit_rdData false 0 32).
    + unfold ev,both. cbn [evalExpr]. fold rd. rewrite active_enable, Running, F.
      destruct live,running; reflexivity.
    + intro Bad. discriminate Bad.
  - apply (guarded_eq_intro (both w__GEN_262 w__checkInst_T_4)
          w_io_writeback_rdData w__GEN_159 false 0 32).
    + unfold ev,both. cbn [evalExpr]. fold rd. rewrite active_enable, Running, F.
      destruct live,running; reflexivity.
    + intro Bad. discriminate Bad.
Qed.

Theorem trap_guards i :
  (irq = true \/ pf_inst slot_in = true \/ pf_load slot_in = true \/
   pf_store slot_in = true \/ illegal slot_in = true \/ inst_type slot_in = 9%N) ->
  fault = true -> (67 <= i <= 70)%nat -> HumaGuarded s i.
Proof.
  intros D F. apply nonwriter_guards.
  - unfold monitor_we, reclaim.
    destruct D as [->|[->|[->|[->|[->| ->]]]]];
      rewrite ?N.eqb_refl, ?orb_true_r, ?orb_true_l, ?negb_true_iff;
      cbn [negb]; now rewrite ?andb_false_r.
  - unfold writes. now rewrite F.
Qed.

(* Refinement interface at one slot.  Match the RAT's per-entry write mask
   to the reference destination, and the newly visible register to the
   reference next value.  This leaves data provenance (ALU/M/load/CSR etc.)
   and the reference's internal commit/next correspondence to ISA proofs. *)
Definition destination_refines :=
  forall r, (0 < r < 32)%N ->
    hit irq r slot_in = (negb fault && N.eqb (N.of_nat addr) r).

Hypothesis Destination : live = true -> running = true -> destination_refines.
Lemma enable_refines : live = true -> running = true -> monitor_we irq slot_in = writes.
Proof.
  intros L R. pose proof (Destination L R) as D. unfold destination_refines in D. unfold writes.
  destruct (monitor_we irq slot_in) eqn:E.
  - unfold monitor_we in E. rewrite !andb_true_iff, negb_true_iff, N.eqb_neq, N.ltb_lt in E.
    specialize (D (areg slot_in) ltac:(lia)).
    unfold hit in D. rewrite (proj1 (proj1 E)), N.eqb_refl in D.
    symmetry in D. apply andb_true_iff in D as [F A]. apply N.eqb_eq in A.
    rewrite F. assert ((addr =? 0)%nat = false) as -> by (apply Nat.eqb_neq; lia).
    reflexivity.
  - destruct fault; [reflexivity|]. destruct (Nat.eq_dec addr 0) as [->|NZ]; [reflexivity|].
    specialize (D (N.of_nat addr) ltac:(lia)).
    rewrite <- monitor_hit_correct in D by lia. unfold monitor_hit in D.
    rewrite E, N.eqb_refl in D. discriminate D.
Qed.

Lemma destination_refines_write : writing = true ->
  Z.of_N dut_addr = Z.of_nat addr /\ monitor_hit irq (N.of_nat addr) slot_in = true.
Proof.
  unfold writing, writes. rewrite !andb_true_iff. intros [[L [F A]] R].
  apply negb_true_iff in A. apply Nat.eqb_neq in A.
  pose proof (Destination L R (N.of_nat addr) ltac:(lia)) as D.
  rewrite <- monitor_hit_correct in D by lia. rewrite F, N.eqb_refl in D.
  split; [|exact D].
  unfold monitor_hit in D. apply andb_true_iff in D as [_ Eq]. apply N.eqb_eq in Eq.
  unfold dut_addr. rewrite Eq. lia.
Qed.

Variable pre a : bank.
Variable older : list slot.
Hypothesis NewValue : writing = true ->
  Z.of_N (after irq pre post a (slot_in :: older) (N.of_nat addr)) = regs addr.
Hypothesis ReferenceCommit : writing = true ->
  rd w_specCore_io_commit_rdData = word (regs addr) 32.

Lemma data_refines : writing = true -> Z.of_N dut_data = regs addr.
Proof.
  intro W. specialize (NewValue W).
  unfold after in NewValue. cbn [LatestVisibleWrite.latest] in NewValue.
  unfold monitor_port at 1 in NewValue.
  rewrite (proj2 (destination_refines_write W)) in NewValue. exact NewValue.
Qed.

Theorem wb_guarded i : (67 <= i <= 70)%nat -> HumaGuarded s i.
Proof.
  intro I. assert (i = 67%nat \/ i = 68%nat \/ i = 69%nat \/ i = 70%nat) by lia.
  destruct H as [->|[->|[->| ->]]].
  - apply wb67. exact enable_refines.
  - apply wb68. intros W. exact (proj1 (destination_refines_write W)).
  - apply (wb_data w_specCore_io_commit_rdData).
    intro W. rewrite (data_refines W). exact (ReferenceCommit W).
  - apply (wb_data w__GEN_159). intro W. rewrite (data_refines W). exact mux_result.
Qed.

End WB.

Definition wb_pin (s : Sample) :=
  wfind observer_decls [] (fst (sample_state s)) HMapEmpty.

Definition wb_contract (s : Sample) :=
  exists addr regs fault live running irq slot_in pre post a older,
    (addr < 32)%nat /\
    wb_pin s w_specCore_io_commit_rdAddr = word (Z.of_nat addr) 5 /\
    (forall i, (i < 32)%nat -> wb_pin s (next_wire i) = word (regs i) 32) /\
    wb_pin s w_specCore_io_commit_exception = flag fault /\
    wb_pin s w_io_instCommit_valid = flag live /\
    wb_pin s w__checkInst_T_4 = flag running /\
    wb_pin s w_io_writeback_rdWen = flag (monitor_we irq slot_in) /\
    wb_pin s w_io_writeback_rdAddr = word (Z.of_N (dut_addr slot_in)) 5 /\
    wb_pin s w_io_writeback_rdData = word (Z.of_N (dut_data slot_in post)) 32 /\
    (live = true -> running = true -> destination_refines addr fault irq slot_in) /\
    (writing addr fault live running = true ->
       Z.of_N (after irq pre post a (slot_in :: older) (N.of_nat addr)) = regs addr) /\
    (writing addr fault live running = true ->
       wb_pin s w_specCore_io_commit_rdData = word (regs addr) 32).

Theorem wb_guards s i :
  wb_settled s -> wb_contract s -> (67 <= i <= 70)%nat -> HumaGuarded s i.
Proof.
  intros H (addr & regs & fault & live & running & irq & sl & pre & post & a & older &
    R & A & D & F & L & N & W & DA & DD & Destination & NewValue & ReferenceCommit).
  exact (wb_guarded s H addr regs R A D fault F live running L N irq sl post W DA DD
    Destination pre a older NewValue ReferenceCommit i).
Qed.
Print Assumptions wb_guards.
Print Assumptions trap_guards.
