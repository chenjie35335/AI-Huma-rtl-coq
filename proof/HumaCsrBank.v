(* Checker.scala:421,423. Repeated fields are aliases in checkTable.
   Port binding and the DUT/reference step equations are explicit premises. *)
From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaGuard HumaCsr.
Import ListNotations CheckerWithAction_Circuit.
Local Open Scope Z_scope.
#[local] Existing Instance HumaGuard.native_vids.
#[local] Existing Instance HumaGuard.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque observer_decls.

Record Field := field { before : nat; actual : nat; expected : nat; width : Z }.
Definition check_table : list Field := [
  field w_io_privilege_mode w_io_nextPrivilege_mode
        w_specCore_io_next_privilege_mode 2;
  field w_io_privilege_csr_misa w_io_nextPrivilege_csr_misa
        w_specCore_io_next_privilege_csr_misa 32;
  field w_io_privilege_csr_mvendorid w_io_nextPrivilege_csr_mvendorid
        w_specCore_io_next_privilege_csr_mvendorid 32;
  field w_io_privilege_csr_marchid w_io_nextPrivilege_csr_marchid
        w_specCore_io_next_privilege_csr_marchid 32;
  field w_io_privilege_csr_mimpid w_io_nextPrivilege_csr_mimpid
        w_specCore_io_next_privilege_csr_mimpid 32;
  field w_io_privilege_csr_mhartid w_io_nextPrivilege_csr_mhartid
        w_specCore_io_next_privilege_csr_mhartid 32;
  field w_io_privilege_csr_mstatus w_io_nextPrivilege_csr_mstatus
        w_specCore_io_next_privilege_csr_mstatus 32;
  field w_io_privilege_csr_mscratch w_io_nextPrivilege_csr_mscratch
        w_specCore_io_next_privilege_csr_mscratch 32;
  field w_io_privilege_csr_mtvec w_io_nextPrivilege_csr_mtvec
        w_specCore_io_next_privilege_csr_mtvec 32;
  field w_io_privilege_csr_mcounteren w_io_nextPrivilege_csr_mcounteren
        w_specCore_io_next_privilege_csr_mcounteren 32;
  field w_io_privilege_csr_mip w_io_nextPrivilege_csr_mip
        w_specCore_io_next_privilege_csr_mip 32;
  field w_io_privilege_csr_mie w_io_nextPrivilege_csr_mie
        w_specCore_io_next_privilege_csr_mie 32;
  field w_io_privilege_csr_mepc w_io_nextPrivilege_csr_mepc
        w_specCore_io_next_privilege_csr_mepc 32;
  field w_io_privilege_csr_mcause w_io_nextPrivilege_csr_mcause
        w_specCore_io_next_privilege_csr_mcause 32;
  field w_io_privilege_csr_mtval w_io_nextPrivilege_csr_mtval
        w_specCore_io_next_privilege_csr_mtval 32;
  field w_io_privilege_csr_medeleg w_io_nextPrivilege_csr_medeleg
        w_specCore_io_next_privilege_csr_medeleg 32;
  field w_io_privilege_csr_mideleg w_io_nextPrivilege_csr_mideleg
        w_specCore_io_next_privilege_csr_mideleg 32;
  field w_io_privilege_csr_scounteren w_io_nextPrivilege_csr_scounteren
        w_specCore_io_next_privilege_csr_scounteren 32;
  field w_io_privilege_csr_scause w_io_nextPrivilege_csr_scause
        w_specCore_io_next_privilege_csr_scause 32;
  field w_io_privilege_csr_stvec w_io_nextPrivilege_csr_stvec
        w_specCore_io_next_privilege_csr_stvec 32;
  field w_io_privilege_csr_sepc w_io_nextPrivilege_csr_sepc
        w_specCore_io_next_privilege_csr_sepc 32;
  field w_io_privilege_csr_stval w_io_nextPrivilege_csr_stval
        w_specCore_io_next_privilege_csr_stval 32;
  field w_io_privilege_csr_mstatus w_io_nextPrivilege_csr_mstatus
        w_specCore_io_next_privilege_csr_mstatus 32;
  field w_io_privilege_csr_mie w_io_nextPrivilege_csr_mie
        w_specCore_io_next_privilege_csr_mie 32;
  field w_io_privilege_csr_mip w_io_nextPrivilege_csr_mip
        w_specCore_io_next_privilege_csr_mip 32;
  field w_io_privilege_csr_sscratch w_io_nextPrivilege_csr_sscratch
        w_specCore_io_next_privilege_csr_sscratch 32;
  field w_io_privilege_csr_satp w_io_nextPrivilege_csr_satp
        w_specCore_io_next_privilege_csr_satp 32;
  field w_io_privilege_csr_pmpcfg_0 w_io_nextPrivilege_csr_pmpcfg_0
        w_specCore_io_next_privilege_csr_pmpcfg_0 32;
  field w_io_privilege_csr_pmpcfg_1 w_io_nextPrivilege_csr_pmpcfg_1
        w_specCore_io_next_privilege_csr_pmpcfg_1 32;
  field w_io_privilege_csr_pmpcfg_2 w_io_nextPrivilege_csr_pmpcfg_2
        w_specCore_io_next_privilege_csr_pmpcfg_2 32;
  field w_io_privilege_csr_pmpcfg_3 w_io_nextPrivilege_csr_pmpcfg_3
        w_specCore_io_next_privilege_csr_pmpcfg_3 32;
  field w_io_privilege_csr_pmpaddr_0 w_io_nextPrivilege_csr_pmpaddr_0
        w_specCore_io_next_privilege_csr_pmpaddr_0 32;
  field w_io_privilege_csr_pmpaddr_1 w_io_nextPrivilege_csr_pmpaddr_1
        w_specCore_io_next_privilege_csr_pmpaddr_1 32;
  field w_io_privilege_csr_pmpaddr_2 w_io_nextPrivilege_csr_pmpaddr_2
        w_specCore_io_next_privilege_csr_pmpaddr_2 32;
  field w_io_privilege_csr_pmpaddr_3 w_io_nextPrivilege_csr_pmpaddr_3
        w_specCore_io_next_privilege_csr_pmpaddr_3 32].

Definition checked : @VExpr nat :=
  VExprBinOp VBinBAnd (VExprId w_io_instCommit_valid) (VExprId w__checkInst_T_4).
Definition comparison (f : Field) (p : nat) :=
  VStatementCond checked
    (Some (VStatementItemBlockingAssignNormal (VExprId p)
      (VExprBinOp VBinEq (VExprId (actual f)) (VExprId (expected f))))) None.

Lemma table_matches k :
  (k < 35)%nat ->
  exists f p, nth_error check_table k = Some f /\
              nth_error assertion_body (27+k) = Some (comparison f p).
Proof.
  do 35 (destruct k; [intros; eexists; eexists; split; reflexivity|]).
  lia.
Qed.

(* Per-field transition. A masked write also expresses a hardware field
   update, e.g. an M-trap writes MPP, MPIE and MIE while holding other bits.
   An injection disjoint from the supervisor bits is invisible through
   report_mip. SEIP is excluded from this frame rule. *)
Inductive Effect :=
  | Hold
  | Modify (cmd : Cmd) (readMask writeMask src : N)
  | InjectMachine (mask data : N)
  | SaveEpc (pc : N)
  | EnterMode (machine supervisor : bool)
  | ReturnMode (mret sret : bool) (status : N).
Definition admissible (e : Effect) : Prop :=
  match e with
  | Modify _ r w _ => N.land r w = w
  | InjectMachine m _ => N.land m 0x222 = 0%N
  | SaveEpc pc => N.testbit pc 0 = false
  | _ => True
  end.
Definition dut_post (q : N) (e : Effect) : N :=
  match e with
  | Hold => merged q false false 0 0 0
  | Modify c r w src => merged q false true 0 w (rmw c (N.land q r) src)
  | InjectMachine m data => report_mip (injected q true m data)
  | SaveEpc pc => merged q true false pc 0 0
  | EnterMode mt st => if mt then 3 else if st && negb mt then 1 else q
  | ReturnMode m s status =>
      if m then N.land (N.shiftr status 11) 3
      else if s && negb m then N.land (N.shiftr status 8) 1 else q
  end%N.
Definition spec_post (q : N) (e : Effect) : N :=
  match e with
  | Hold => q
  | Modify c _ w src => masked_effect c q src w
  | InjectMachine _ _ => report_mip q
  | SaveEpc pc => N.clearbit pc 0
  | EnterMode mt st => if mt then 3 else if st then 1 else q
  | ReturnMode m s status =>
      if m then N.land (N.shiftr status 11) 3
      else if s then N.land (N.shiftr status 8) 1 else q
  end%N.

Lemma field_step q e : admissible e -> dut_post q e = spec_post q e.
Proof.
  destruct e as [|c r w src|m d|pc|mt st|m s status]; cbn [admissible dut_post spec_post merged injected].
  - reflexivity.
  - intro H. apply masked_rmw, read_mask_covers_write, H.
  - apply mip_machine_injection_frame.
  - intro H. symmetry. apply N.bits_inj. intro i.
    destruct (N.eq_dec i 0) as [->|Hne].
    + now rewrite N.clearbit_eq.
    + now rewrite N.clearbit_neq by congruence.
  - destruct mt, st; reflexivity.
  - destruct m, s; reflexivity.
Qed.

Section Observation.
Variable s : Sample.
Let read := @wfind SZ_sz_ops HumaGuard.native_vids HumaGuard.native_vidops (@hmap_array_ops HumaGuard.native_vids) observer_decls [] (fst (sample_state s)) HMapEmpty.
Definition bits (f : Field) (v : N) : trsOk State :=
  Sret (HMapBits (Build_SZ (Z.of_N v) (width f) false)).
Definition active :=
  exists g, evalExpr observer_decls fmapEmpty [] (fst (sample_state s)) HMapEmpty checked = Sret g /\
            sz_is_zero (hbits g) = false.

Definition field_contract (f : Field) : Prop :=
  exists q e, admissible e /\
    read (before f) = bits f (match e with InjectMachine _ _ => report_mip q | _ => q end) /\
    read (actual f) = bits f (dut_post q e) /\
    read (expected f) = bits f (spec_post q e).

Theorem csr_guarded i :
  (27 <= i < 62)%nat ->
  (active -> forall f, In f check_table -> field_contract f) ->
  HumaGuarded s i.
Proof.
  intros Ri C.
  replace i with (27 + (i-27))%nat by lia.
  destruct (table_matches (i-27) ltac:(lia)) as [f [p [Hf Hp]]].
  unfold HumaGuarded. rewrite Hp.
  cbn [comparison guarded_stmt]. intros g v Eg Ev Egon.
  destruct (C (ex_intro _ g (conj Eg Egon)) f (nth_error_In _ _ Hf))
    as [q [e [He [_ [A B]]]]].
  rewrite (field_step q e He) in A.
  cbn [evalExpr] in Ev. unfold read in A, B. rewrite A, B in Ev.
  inversion Ev; subst.
  change (Z.b2z (Z.eqb (Z.of_N (spec_post q e) mod 2^width f)
                        (Z.of_N (spec_post q e) mod 2^width f)) = 1).
  now rewrite Z.eqb_refl.
Qed.

Definition action_bit (v : bool) : trsOk State :=
  Sret (HMapBits (Build_SZ (Z.b2z v) 1 false)).
Definition action_code (v : N) : trsOk State :=
  Sret (HMapBits (Build_SZ (Z.of_N v) 32 false)).

(* m and s are the six enabled sources. A synchronous exception comparison
   needs a common synchronous classification only when no IRQ takes priority.
   The implication excludes only a reference-only interrupt, not concurrent
   interrupts that are resolved to different causes. *)
Definition event_contract : Prop :=
  exists (m sup d : Sources) (enM enS syncD syncR : bool),
    let mg := gate enM m in
    let sg := gate enS sup in
    let u := gate enM (split sup d false) in
    let dg := gate enS (split sup d true) in
    let taken := (any mg || any sg)%bool in
    let evt := spec_irq mg u dg in
    (enS = true -> enM = true) /\
    (any u = true -> taken = true) /\
    (taken = false -> syncD = syncR) /\
    read w_io_instCommit_excp = action_bit (taken || syncD) /\
    read w_io_interrupt = action_bit taken /\
    read w_specCore_io_commit_exception = action_bit (has_code evt || syncR) /\
    read w_specCore_io_event_intrNO = action_code (event_code evt).

Definition csr_contract : Prop :=
  active -> event_contract /\ forall f, In f check_table -> field_contract f.

Lemma event_wires :
  event_contract ->
  exists excp code,
    (code < 2^32)%N /\
    read w_io_instCommit_excp = action_bit excp /\
    read w_specCore_io_commit_exception = action_bit excp /\
    read w_io_interrupt = action_bit (negb (N.eqb code 0)) /\
    read w_specCore_io_event_intrNO = action_code code.
Proof.
  intros (m & sup & d & enM & enS & sd & sr & Hen & Hu & Hs & D & I & E & R).
  pose proof (proj2 (irq_presence m sup d enM enS Hen) Hu) as H.
  cbn zeta in H. rewrite <- H in E.
  exists (any (gate enM m) || any (gate enS sup) || sd)%bool,
    (event_code (spec_irq (gate enM m) (gate enM (split sup d false))
                         (gate enS (split sup d true)))).
  split; [apply representable_irq|]. split; [exact D|].
  split.
  - rewrite E. destruct (any (gate enM m) || any (gate enS sup))%bool;
      [reflexivity|specialize (Hs eq_refl); subst; reflexivity].
  - unfold has_code in H. rewrite <- H. now split.
Qed.

Lemma exception_guard : csr_contract -> HumaGuarded s 25.
Proof.
  intro C.
  change (guarded_stmt observer_decls (fst (sample_state s))
    (VStatementCond checked
      (Some (VStatementItemBlockingAssignNormal (VExprId w_property_25)
        (VExprBinOp VBinEq (VExprId w_io_instCommit_excp)
           (VExprId w_specCore_io_commit_exception)))) None)).
  cbn [guarded_stmt]. intros g v Eg Ev Egon.
  destruct (event_wires (proj1 (C (ex_intro _ g (conj Eg Egon)))))
    as (b & n & _ & D & E & _).
  unfold read in D, E. cbn [evalExpr] in Ev. rewrite D, E in Ev.
  destruct b; inversion Ev; reflexivity.
Qed.

Lemma interrupt_guard : csr_contract -> HumaGuarded s 26.
Proof.
  intro C.
  change (guarded_stmt observer_decls (fst (sample_state s))
    (VStatementCond checked
      (Some (VStatementItemBlockingAssignNormal (VExprId w_property_26)
        (VExprBinOp VBinEq (VExprId w_io_interrupt)
           (VExprUniOp VUniOr (VExprId w_specCore_io_event_intrNO))))) None)).
  cbn [guarded_stmt]. intros g v Eg Ev Egon.
  destruct (event_wires (proj1 (C (ex_intro _ g (conj Eg Egon)))))
    as (b & n & R & _ & _ & D & E).
  unfold read in D, E. cbn [evalExpr] in Ev. rewrite D, E in Ev.
  inversion Ev; subst.
  change (Z.b2z (Z.eqb ((Z.b2z (negb (N.eqb n 0))) mod 2)
    ((Z.b2z (negb (Z.eqb (Z.of_N n mod 2^32) 0))) mod 2)) = 1).
  rewrite (Z.mod_small (Z.of_N n) (2^32)) by lia. destruct n; reflexivity.
Qed.

Theorem csr_guards i :
  csr_contract -> (25 <= i < 62)%nat -> HumaGuarded s i.
Proof.
  intros C Ri.
  destruct (Nat.eq_dec i 25) as [->|N25]; [now apply exception_guard|].
  destruct (Nat.eq_dec i 26) as [->|N26]; [now apply interrupt_guard|].
  apply csr_guarded; [lia|intros H; exact (proj2 (C H))].
Qed.
End Observation.
