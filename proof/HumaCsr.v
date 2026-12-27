(* Local equations for rv32-legacy b5a3b52 and CheckerWithAction.
   This file works below the cycle refinement layer. The correspondence
   between generated SV evaluation and these equations remains separate. *)
From Coq Require Import Bool NArith.
Open Scope N_scope.
Open Scope bool_scope.

(* huma_csr.svh and RiscvTrans.irq_enabled. Hardware lines are sampled
   from the registered interrupt state, before same-edge injections. *)
Definition report_mip (q : N) := N.land q 0x222.
Definition report_lines (q : N) := N.land q 0x888.
Definition pending (mip lines : N) :=
  N.lor (N.land mip 0x222) (N.land lines 0xa88).

Theorem pending_reconstruction q :
  pending (report_mip q) (report_lines q) = N.land q 0xaaa.
Proof.
  unfold pending, report_mip, report_lines.
  rewrite <- !N.land_assoc, <- N.land_lor_distr_r. reflexivity.
Qed.

Theorem enabled_reconstruction q mie :
  N.land (pending (report_mip q) (report_lines q)) mie =
  N.land (N.land q mie) 0xaaa.
Proof.
  rewrite pending_reconstruction, <- !N.land_assoc, (N.land_comm 0xaaa).
  reflexivity.
Qed.

(* csr_wbuf / csr_regfile. The three commands also cover immediate variants,
   once the input operand has been selected. N.ldiff avoids a width-sensitive
   complement, as the complemented value always occurs beneath an AND. *)
Inductive Cmd := Write | SetBits | ClearBits.
Definition rmw (cmd : Cmd) (old src : N) :=
  match cmd with
  | Write => src
  | SetBits => N.lor src old
  | ClearBits => N.ldiff old src
  end.
Definition merge (old mask data : N) :=
  N.lor (N.ldiff old mask) (N.land data mask).
Definition masked_effect (cmd : Cmd) (old src mask : N) :=
  match cmd with
  | Write => merge old mask src
  | SetBits => N.lor old (N.land src mask)
  | ClearBits => N.ldiff old (N.land src mask)
  end.

(* CSRRS/RC may sample a read-masked old value. It suffices that every
   writable bit has the same old value, even when read-only bits differ. *)
Theorem masked_rmw cmd old visible src mask :
  N.land visible mask = N.land old mask ->
  merge old mask (rmw cmd visible src) = masked_effect cmd old src mask.
Proof.
  intros H. apply N.bits_inj. intro i.
  apply (f_equal (fun w => N.testbit w i)) in H. cbn beta in H.
  rewrite !N.land_spec in H.
  destruct cmd; unfold masked_effect, merge, rmw;
    repeat rewrite N.lor_spec || rewrite N.ldiff_spec || rewrite N.land_spec;
    destruct (N.testbit mask i), (N.testbit old i), (N.testbit visible i),
             (N.testbit src i); try discriminate; reflexivity.
Qed.

Lemma read_mask_covers_write old rmask wmask :
  N.land rmask wmask = wmask ->
  N.land (N.land old rmask) wmask = N.land old wmask.
Proof. intros H. now rewrite <- N.land_assoc, H. Qed.

(* Any SIE/SIP write is filtered by the dynamic delegation register. *)
Theorem supervisor_alias cmd old src deleg wmask :
  N.land 0x222 wmask = wmask ->
  merge old (N.land wmask deleg)
    (rmw cmd (N.land old (N.land 0x222 deleg)) src) =
  masked_effect cmd old src (N.land wmask deleg).
Proof.
  intro H. apply masked_rmw, read_mask_covers_write.
  rewrite <- N.land_assoc, (N.land_comm deleg), <- N.land_assoc,
          N.land_diag, N.land_assoc, H. reflexivity.
Qed.

(* General post-state sampling rule for the enabled D flip-flops.
   'merged' corresponds to the combinational data before the external
   injection stage. The stage is identity when its valid bits are zero. *)
Definition merged (q : N) (trap hit : bool) (tval mask data : N) :=
  if hit then merge q mask data else if trap then tval else q.
Definition injected (value : N) (active : bool) (mask bits : N) :=
  if active then merge value mask bits else value.

Theorem regs_d_is_post q trap hit tval mask data active imask ibits :
  let d := injected (merged q trap hit tval mask data) active imask ibits in
  (if trap || hit || active then d else q) = d.
Proof. destruct trap, hit, active; reflexivity. Qed.

Lemma mip_machine_injection_frame q mask bits :
  N.land mask 0x222 = 0 ->
  report_mip (merge q mask bits) = report_mip q.
Proof.
  intros H. apply N.bits_inj. intro i.
  apply (f_equal (fun w => N.testbit w i)) in H. cbn beta in H.
  rewrite N.land_spec, N.bits_0 in H.
  unfold report_mip, merge.
  repeat rewrite N.lor_spec || rewrite N.ldiff_spec || rewrite N.land_spec.
  destruct (N.testbit 0x222 i), (N.testbit mask i),
    (N.testbit q i), (N.testbit bits i); try discriminate; reflexivity.
Qed.

(* csr_irq, csr_trap_class and ExceptionSupport.interruptCause.
   A triple is ordered software, timer, external as in the RTL. 'm' is
   the enabled M triple after global gating. mideleg writes only bits
   1/5/9, so no M source can be delegated from a reset-reachable bank. *)
Record Sources := sources { sw : bool; ti : bool; ex : bool }.
Definition any (a : Sources) := sw a || ti a || ex a.
Definition gate (en : bool) (a : Sources) :=
  sources (en && sw a) (en && ti a) (en && ex a).
Definition split (a d : Sources) (toS : bool) :=
  sources (sw a && Bool.eqb (sw d) toS)
          (ti a && Bool.eqb (ti d) toS)
          (ex a && Bool.eqb (ex d) toS).
Inductive Event := NonePending | Machine (code : N) | Supervisor (code : N).

Definition dut_irq (m s : Sources) :=
  if sw m then Machine 3 else if ti m then Machine 7 else if ex m then Machine 11
  else if ex s then Supervisor 9 else if ti s then Supervisor 5
  else if sw s then Supervisor 1 else NonePending.
Definition spec_irq (m undelegated delegated : Sources) :=
  if ex m then Machine 11 else if sw m then Machine 3 else if ti m then Machine 7
  else if ex undelegated then Machine 9 else if sw undelegated then Machine 1
  else if ti undelegated then Machine 5 else if ex delegated then Supervisor 9
  else if sw delegated then Supervisor 1 else if ti delegated then Supervisor 5
  else NonePending.

Definition irq_domain (m u s : Sources) :=
  if any m then negb (ex m && (sw m || ti m))
  else negb (any u) && (ex s || negb (sw s && ti s)).

Lemma machine_precedence m u s d :
  any m = true ->
  (dut_irq m s = spec_irq m u d <-> irq_domain m u s = true).
Proof.
  destruct m as [[] [] []]; simpl; intro H; try discriminate;
    unfold dut_irq, spec_irq, irq_domain, any; simpl; split;
    intro; try discriminate; reflexivity.
Qed.

Lemma undelegated_conflict m u s d :
  any m = false -> any u = true ->
  (dut_irq m s = spec_irq m u d <-> irq_domain m u s = true).
Proof.
  destruct m as [[] [] []]; simpl; intro H; try discriminate.
  destruct u as [[] [] []]; simpl; intro Hu; try discriminate;
    unfold dut_irq, spec_irq, irq_domain, any; simpl;
    destruct (ex s), (ti s), (sw s); split; discriminate.
Qed.

Lemma gate_split s d enM enS :
  (enS = true -> enM = true) ->
  any (gate enM (split s d false)) = false ->
  gate enS (split s d true) = gate enS s.
Proof.
  destruct enS, enM; intros H; try (specialize (H eq_refl); discriminate);
    try (intros; reflexivity).
  destruct s as [[] [] []], d as [[] [] []]; simpl; intro; try discriminate; reflexivity.
Qed.

(* Exact exclusion, including simultaneous interrupts at either level.
   In particular, lower priority S conflicts do not restrict a winning M
   interrupt. The gate implication holds in all three implemented modes. *)
Theorem irq_agreement m s d enM enS :
  (enS = true -> enM = true) ->
  let mg := gate enM m in
  let sg := gate enS s in
  let u := gate enM (split s d false) in
  let dg := gate enS (split s d true) in
  dut_irq mg sg = spec_irq mg u dg <-> irq_domain mg u sg = true.
Proof.
  intros Hen mg sg u dg.
  destruct (any mg) eqn:Hm; [now apply machine_precedence|].
  destruct (any u) eqn:Hu; [now apply undelegated_conflict|].
  assert (dg = sg) as Hd by (apply gate_split with enM; assumption).
  rewrite Hd. clear Hd. unfold irq_domain. rewrite Hm, Hu.
  generalize Hm Hu. clear Hm Hu. generalize mg u sg.
  intros [[] [] []] [[] [] []] [[] [] []]; simpl; intros;
    try discriminate; split; intro; try discriminate; reflexivity.
Qed.

Example simultaneous_timer_external :
  let m := sources false true true in
  let s := sources false false false in
  dut_irq m s = Machine 7 /\ spec_irq m s s = Machine 11.
Proof. split; reflexivity. Qed.

(* The action checker compares the presence of a trap/interrupt independently
   from the cause register. Cause-priority differences need not be excluded
   for these two assertions. *)
Definition event_code (e : Event) :=
  match e with NonePending => 0 | Machine c | Supervisor c => c end.
Definition has_code (e : Event) :=
  negb (N.eqb (event_code e) 0).

Lemma spec_irq_present m u d :
  has_code (spec_irq m u d) = (any m || any u || any d).
Proof.
  destruct m as [[] [] []]; try reflexivity;
    destruct u as [[] [] []]; try reflexivity;
    destruct d as [[] [] []]; reflexivity.
Qed.

Lemma representable_irq m u d :
  (event_code (spec_irq m u d) < 2 ^ 32)%N.
Proof.
  destruct m as [[] [] []]; try reflexivity;
    destruct u as [[] [] []]; try reflexivity;
    destruct d as [[] [] []]; reflexivity.
Qed.

Theorem irq_presence m s d enM enS :
  (enS = true -> enM = true) ->
  let mg := gate enM m in
  let sg := gate enS s in
  let u := gate enM (split s d false) in
  let dg := gate enS (split s d true) in
  (any mg || any sg) = has_code (spec_irq mg u dg) <->
  (any u = true -> (any mg || any sg) = true).
Proof.
  intros Hen mg sg u dg.
  rewrite spec_irq_present.
  destruct (any u) eqn:Hu.
  - rewrite Bool.orb_true_r, Bool.orb_true_l. intuition.
  - assert (dg = sg) as Hd by (apply gate_split with enM; assumption).
    rewrite Hd, Bool.orb_false_r. intuition discriminate.
Qed.
