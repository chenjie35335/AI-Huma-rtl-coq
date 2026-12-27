(* rv32-legacy b5a3b52, RVC_ENABLE = 0, ROB_COMPACT = 1.
   Local contracts of the ROB, BRU and the sampling logic in huma_pc.svh.
   The generated trace adapter must supply actual signal histories and
   correspondence of operands, immediates, PCs and the final BRU writer. *)
From Coq Require Import NArith ZArith List Bool Lia.
From Huma Require Import LatestVisibleWrite.
Import ListNotations.
Local Open Scope N_scope.

(* rob_core_cpt: the group mask reduces ok[0..k] by AND.
   Interrupts and other serializing operations can only retire at slot 0. *)
Fixpoint prefix_ok (ok : nat -> bool) (k : nat) : bool :=
  match k with O => ok O | S j => prefix_ok ok j && ok k end.
Definition commit (single group : bool) (ok : nat -> bool) (k : nat) :=
  if single then Nat.eqb k O else group && prefix_ok ok k.

Lemma commit_prefix single group ok k :
  commit single group ok (S k) = true -> commit single group ok k = true.
Proof.
  destruct single, group; cbn [commit prefix_ok]; try discriminate.
  simpl. intros H. now apply andb_true_iff in H as [H _].
Qed.

Lemma flush_single (single group interrupt special : bool) ok k :
  single && (special || interrupt) = true ->
  commit single group ok k = Nat.eqb k O.
Proof. destruct single; [reflexivity|discriminate]. Qed.

(* Replay one physical ROB cell, independently of the rotating head.
   Histories are newest-first. The shadow never samples a later LSU/BRU
   write-back. Killed slots become unobservable until a fresh fire. *)
Record sample := {
  rst_n : bool; flush : bool; clear_commit : bool; clear_branch : bool;
  fire_we : bool; dispatch_inst : N; wb_diag : option N
}.
Record cell := { live : bool; shadow : N; diag : N }.
Definition zero_cell := Build_cell false 0 0.
Definition port e :=
  if rst_n e then if fire_we e then Some (dispatch_inst e) else None else Some 0.
Definition step e s :=
  if rst_n e then
    Build_cell (negb (flush e) &&
       (fire_we e || (negb (clear_commit e || clear_branch e) && live s)))
      (if fire_we e then dispatch_inst e else shadow s)
      (if fire_we e then dispatch_inst e else
         match wb_diag e with Some v => v | None => diag s end)
  else zero_cell.
Definition transition e s t := t = step e s.

Theorem shadow_latest h s :
  replay zero_cell transition h s -> shadow s = latest port id 0 h.
Proof.
  apply (replay_latest port id 0 shadow zero_cell transition eq_refl).
  intros e prev cur ->. unfold step, port. destruct (rst_n e), (fire_we e); reflexivity.
Qed.

Theorem live_instruction h s :
  replay zero_cell transition h s -> live s = true ->
  exists newer e older, h = newer ++ e :: older /\
    rst_n e = true /\ fire_we e = true /\ flush e = false /\
    Forall (fun x => port x = None) newer /\ shadow s = dispatch_inst e.
Proof.
  intro R. induction R as [|h s e t R IH T]; [discriminate|].
  unfold transition in T. subst t. unfold step.
  destruct (rst_n e) eqn:E; [|discriminate].
  destruct (flush e) eqn:F; [discriminate|].
  destruct (fire_we e) eqn:W.
  - intros _. exists [], e, h. repeat split; auto.
  - cbn. intros H. apply andb_true_iff in H as [_ H].
    destruct (IH H) as (newer & f & older & -> & A & B & C & D & G).
    exists (e :: newer), f, older. repeat split; auto.
    constructor; auto. unfold port. now rewrite E, W.
Qed.

(* rob_make_event selects a branch diag even on a port carrying a fault.
   The chronological order within a cycle is ascending port number.
   A replay list stores the already folded update of all ports, with a
   same-cycle allocation taking priority over every write-back. *)
Definition diag_port e :=
  if rst_n e then if fire_we e then Some (dispatch_inst e) else wb_diag e
  else Some 0.

Lemma last_diag newer e older s value :
  replay zero_cell transition (newer ++ e :: older) s ->
  Forall (fun x => diag_port x = None) newer ->
  rst_n e = true -> fire_we e = false -> wb_diag e = Some value ->
  diag s = value.
Proof.
  intros R Quiet E W D.
  assert (L : diag s = latest diag_port id 0 (newer ++ e :: older)).
  { apply (replay_latest diag_port id 0 diag zero_cell transition eq_refl); auto.
    intros x prev cur ->. unfold step, diag_port.
    destruct (rst_n x), (fire_we x), (wb_diag x); reflexivity. }
  rewrite L, latest_skip by exact Quiet.
  cbn [latest]. unfold diag_port. now rewrite E, W, D.
Qed.

(* RV32 arithmetic, interpreting the sign bit exactly as bru.$signed. *)
Definition word x := x mod 2^32.
Definition add x y := word (x + y).
Definition signed x : Z :=
  if x <? 2^31 then Z.of_N x else (Z.of_N x - 2^32)%Z.
Definition jalr_target x := N.land (word x) 4294967294.
Lemma jalr_cat x :
  jalr_target x = N.shiftl (N.shiftr (word x) 1) 1.
Proof.
  change (N.land (word x) (N.lnot (N.ones 1) 32) = N.shiftl (N.shiftr (word x) 1) 1).
  rewrite <- N.ldiff_land_low, N.ldiff_ones_r; [reflexivity|].
  destruct (word x) eqn:H; [reflexivity|].
  apply N.log2_lt_pow2; [lia|]. rewrite <- H. apply N.mod_lt. discriminate.
Qed.

Inductive branch := Beq | Bne | Blt | Bge | Bltu | Bgeu.
Definition bru_condition op x y :=
  match op with
  | Beq => x =? y | Bne => negb (x =? y)
  | Blt => Z.ltb (signed x) (signed y) | Bge => negb (Z.ltb (signed x) (signed y))
  | Bltu => x <? y | Bgeu => negb (x <? y)
  end.
Definition spec_condition op x y :=
  match op with
  | Beq => x =? y | Bne => negb (x =? y)
  | Blt => Z.ltb (signed x) (signed y) | Bge => Z.leb (signed y) (signed x)
  | Bltu => x <? y | Bgeu => y <=? x
  end.
Lemma branch_iff op x y : bru_condition op x y = spec_condition op x y.
Proof. destruct op; cbn [bru_condition spec_condition]; try reflexivity; symmetry; first [apply N.leb_antisym | apply Z.leb_antisym]. Qed.

Inductive control := Jal | Jalr | Cond (op : branch).
Definition bru c pc imm x y :=
  let jump := match c with Cond _ => false | _ => true end in
  let src1 := match c with Jal => false | _ => true end in
  let taken := jump || match c with Cond op => bru_condition op x y | _ => false end in
  let target := if jump && src1 then jalr_target (x + imm) else add pc imm in
  if taken then target else add pc 4.

(* nut-proof IBase.opJumpLink and opBranch, misa.C = 0.  None denotes an
   instruction-address-misaligned exception, not an arbitrary new PC. *)
Definition aligned_target t := if t mod 4 =? 0 then Some t else None.
Definition spec_control c pc imm x y :=
  match c with
  | Jal => aligned_target (add pc imm)
  | Jalr => aligned_target (N.shiftl (N.shiftr (word (x + imm)) 1) 1)
  | Cond op => if spec_condition op x y then aligned_target (add pc imm)
               else Some (add pc 4)
  end.

Theorem bru_refines c pc imm x y npc :
  spec_control c pc imm x y = Some npc -> bru c pc imm x y = npc.
Proof.
  destruct c as [| |op]; unfold bru, spec_control; unfold aligned_target; cbn [orb andb].
  - destruct (add pc imm mod 4 =? 0); congruence.
  - rewrite jalr_cat. destruct (_ mod 4 =? 0); congruence.
  - rewrite branch_iff. destruct (spec_condition op x y), (add pc imm mod 4 =? 0); congruence.
Qed.

(* Bit 1 is not trapped in bru.sv or rob_trap_ctrl.sv. JAL x0,+2. *)
Example misaligned_jal :
  bru Jal 0x80000000 2 0 0 = 0x80000002 /\
  spec_control Jal 0x80000000 2 0 0 = None.
Proof. split; reflexivity. Qed.

Definition ctl (ty : N) := (ty =? 4) || (ty =? 1) || (ty =? 2).
Definition itype c := match c with Jal => 1 | Jalr => 2 | Cond _ => 4 end.
Definition observed (flushing : bool) ty redirect d pc :=
  if flushing then redirect else if ctl ty then d else add pc 4.

Theorem npc_control newer e older s c pc imm x y npc redirect :
  replay zero_cell transition (newer ++ e :: older) s ->
  Forall (fun t => diag_port t = None) newer ->
  rst_n e = true -> fire_we e = false -> wb_diag e = Some (bru c pc imm x y) ->
  spec_control c pc imm x y = Some npc ->
  observed false (itype c) redirect (diag s) pc = npc.
Proof.
  intros R Q E W D S.
  rewrite (last_diag _ _ _ _ _ R Q E W D), (bru_refines _ _ _ _ _ _ S).
  destruct c; reflexivity.
Qed.

Definition redirect_pc (mret sret exception : bool) epc trap bcast_pc :=
  if mret || sret then epc else if exception then trap else add bcast_pc 4.

Theorem npc_seq flushing ty epc trap d pc :
  ctl ty = false ->
  observed flushing ty (redirect_pc false false false epc trap pc) d pc = add pc 4.
Proof. intro H. unfold observed. now rewrite H; destruct flushing. Qed.

Theorem npc_trap ty epc trap bpc d pc :
  observed true ty (redirect_pc false false true epc trap bpc) d pc = trap.
Proof. reflexivity. Qed.

Theorem npc_return ty mret sret exception epc trap bpc d pc :
  mret || sret = true ->
  observed true ty (redirect_pc mret sret exception epc trap bpc) d pc = epc.
Proof. intro H. unfold observed, redirect_pc. now rewrite H. Qed.
