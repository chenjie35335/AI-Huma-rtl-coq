(* RV32 Huma, rv32-legacy b5a3b52.  Local combinational/one-edge facts.
   Slots are newest first, as in ren_last_write.hit_rev and the vendored
   processor-isa-proof/assets/shared-history/LatestVisibleWrite.v.
   The adapter from generated traces to these equations is separate. *)
From Coq Require Import NArith List Bool Lia.
From Huma Require Import LatestVisibleWrite.
Import ListNotations.
Open Scope N_scope.

(* ttg_first_set operates on exactly eight reversed commit requests.
   The exhaustive check is only over the eight selector bits.  Tags,
   old mappings and register data remain symbolic. *)
Fixpoint pack (bs : list bool) : N :=
  match bs with
  | [] => 0
  | b :: tail => if b then N.succ_double (pack tail) else N.double (pack tail)
  end.

Definition first_set (x : N) : N :=
  N.land x ((N.lxor x 255 + 1) mod 256).

Fixpoint priority (bs : list bool) : N :=
  match bs with
  | [] => 0
  | b :: tail => if b then 1 else N.double (priority tail)
  end.

Fixpoint check_masks (n : nat) (P : list bool -> bool) : bool :=
  match n with
  | O => P []
  | S m => check_masks m (fun bs => P (false :: bs)) &&
           check_masks m (fun bs => P (true :: bs))
  end.

Lemma check_masks_spec n P :
  check_masks n P = true -> forall bs, length bs = n -> P bs = true.
Proof.
  induction n as [|n IH] in P |- *.
  - intros H [|b bs] L; [exact H|discriminate].
  - simpl. rewrite andb_true_iff. intros [H0 H1] [|b bs] L; [discriminate|].
    injection L as L. destruct b; [exact (IH _ H1 bs L)|exact (IH _ H0 bs L)].
Qed.

Lemma first_set_correct bs :
  length bs = 8%nat -> first_set (pack bs) = priority bs.
Proof.
  intro L. apply N.eqb_eq.
  exact (check_masks_spec 8 (fun m => first_set (pack m) =? priority m)
           (ltac:(vm_compute; reflexivity)) bs L).
Qed.

(* Each hit carries its seven-bit physical tag.  A non-hit contributes
   zero to the AND-OR mux, independent of its invalid payload. *)
Definition tag_port := (bool * N)%type.
Definition active (p : tag_port) := fst p.
Definition payload (p : tag_port) := snd p.
Definition write (p : tag_port) := if active p then Some (payload p) else None.
Fixpoint mux (sel : N) (ps : list tag_port) : N :=
  match ps with
  | [] => 0
  | p :: tail => N.lor (if N.odd sel then payload p else 0) (mux (N.div2 sel) tail)
  end.

Lemma mux_off ps : mux 0 ps = 0.
Proof. induction ps; [reflexivity|exact IHps]. Qed.

Definition last_write (ps : list tag_port) (old : N) : N :=
  let bits := map active ps in
  if existsb (fun b => b) bits then mux (first_set (pack bits)) ps else old.

Lemma priority_latest ps old :
  (if existsb (fun b => b) (map active ps)
   then mux (priority (map active ps)) ps else old) =
  latest write (fun t => t) old ps.
Proof.
  induction ps as [|[[] tag] tail IH]; [reflexivity| |].
  - change (N.lor tag (mux 0 tail) = tag). rewrite mux_off, N.lor_0_r. reflexivity.
  - cbn [map priority active fst existsb orb mux latest write].
    rewrite N.div2_double.
    assert (Even : forall x, N.odd (N.double x) = false) by (intros [|x]; reflexivity).
    rewrite Even, N.lor_0_l. exact IH.
Qed.

Lemma last_write_latest ps old :
  length ps = 8%nat ->
  last_write ps old = latest write (fun t => t) old ps.
Proof.
  intro L. unfold last_write. rewrite first_set_correct by now rewrite length_map.
  apply priority_latest.
Qed.

(* ren_commit_filter plus the INT domain filter in ren_core.  Move
   elimination affects allocation count, not the architectural update. *)
Record slot := {
  valid : bool; dest_en : bool; pf_inst : bool; pf_load : bool; pf_store : bool;
  illegal : bool; inst_type : N; fp : bool; areg : N; preg : N
}.
Definition reclaim (irq : bool) (s : slot) :=
  s.(valid) && s.(dest_en) &&
  negb (s.(pf_inst) || s.(pf_load) || s.(pf_store) || s.(illegal) ||
        (s.(inst_type) =? 9)) && negb irq && negb s.(fp).

Definition hit irq r s := reclaim irq s && (s.(areg) =? r).
Definition rat_port irq r s : tag_port := (hit irq r s, s.(preg)).
Definition monitor_we irq s :=
  reclaim irq s && negb (s.(areg) =? 0) && (s.(areg) <? 32).
Definition monitor_hit irq r s :=
  monitor_we irq s && ((s.(areg) mod 32) =? r).

Lemma monitor_hit_correct irq r s :
  0 < r < 32 -> monitor_hit irq r s = hit irq r s.
Proof.
  intro Hr. unfold monitor_hit, monitor_we, hit.
  destruct (reclaim irq s); [|reflexivity].
  cbn [andb]. destruct (areg s <? 32) eqn:E.
  - apply N.ltb_lt in E. rewrite N.mod_small by exact E.
    destruct (areg s =? 0) eqn:Z; [|reflexivity].
    apply N.eqb_eq in Z. symmetry. apply N.eqb_neq. lia.
  - apply N.ltb_ge in E. rewrite andb_false_r, andb_false_l.
    symmetry. apply N.eqb_neq. lia.
Qed.

Lemma monitor_x0 irq s : monitor_hit irq 0 s = false.
Proof.
  unfold monitor_hit, monitor_we. destruct (areg s <? 32) eqn:E.
  - rewrite N.mod_small by now apply N.ltb_lt.
    destruct (areg s =? 0); now rewrite ?andb_false_r.
  - now rewrite andb_false_r, andb_false_l.
Qed.

Definition bank := N -> N.
Definition read_tag (p : bank) t := if t =? 0 then 0 else p t.
Definition arch (p a : bank) r := if r =? 0 then 0 else read_tag p (a r).
Definition rat_next irq (a : bank) slots : bank :=
  fun r => last_write (map (rat_port irq r) slots) (a r).
Definition monitor_port irq post r s :=
  if monitor_hit irq r s then Some (read_tag post s.(preg)) else None.

(* For the observation after slot k, take slots = [slot k; ...; slot 0].
   The PRF read uses the state AFTER writeback, even for the oldest slot. *)
Definition after irq pre post a slots r :=
  latest (monitor_port irq post r) (fun v => v) (arch pre a r) slots.

Theorem after_x0 irq pre post a slots :
  after irq pre post a slots 0 = 0.
Proof.
  unfold after. induction slots as [|s slots IH]; [reflexivity|].
  cbn [latest]. unfold monitor_port at 1. now rewrite monitor_x0.
Qed.

Theorem interrupt_hold pre post a slots r :
  after true pre post a slots r = arch pre a r.
Proof.
  unfold after. induction slots as [|s slots IH]; [reflexivity|].
  cbn [latest monitor_port monitor_hit monitor_we reclaim].
  unfold monitor_port, monitor_hit, monitor_we, reclaim.
  simpl. now rewrite andb_false_r.
Qed.

Lemma after_vs_latest irq pre post a slots r :
  0 < r < 32 ->
  (after irq pre post a slots r =
   read_tag post (latest write (fun t => t) (a r) (map (rat_port irq r) slots))
   <->
   (existsb (hit irq r) slots = false ->
    read_tag pre (a r) = read_tag post (a r))).
Proof.
  intro Hr. unfold after. induction slots as [|s slots IH].
  - cbn [latest map existsb]. unfold arch.
    assert (r =? 0 = false) as Z by (apply N.eqb_neq; lia).
    rewrite Z. tauto.
  - cbn [latest map write active payload rat_port fst snd existsb].
    unfold monitor_port at 1. rewrite monitor_hit_correct by exact Hr.
    unfold write at 1. unfold active, payload, rat_port at 1. cbn [fst snd].
    destruct (hit irq r s).
    + split. intros _ Contra. discriminate. intros _. reflexivity.
    + exact IH.
Qed.

(* Exact obligation on a nonreset edge.  This permits arbitrary speculative
   physical writes unless the old mapping survives AND its value changes.
   In particular, a simultaneous write to a newly committed tag needs no
   pre/post stability premise.  Slot order is the reverse of the SV loop. *)
Theorem consistent_iff irq pre post a slots :
  length slots = 8%nat ->
  ((forall r, r < 32 -> after irq pre post a slots r =
                         arch post (rat_next irq a slots) r)
   <->
   (forall r, 0 < r < 32 -> existsb (hit irq r) slots = false ->
       read_tag pre (a r) = read_tag post (a r))).
Proof.
  intro L.
  assert (Step : forall r, 0 < r < 32 ->
     (after irq pre post a slots r = arch post (rat_next irq a slots) r <->
      (existsb (hit irq r) slots = false ->
       read_tag pre (a r) = read_tag post (a r)))).
  { intros r Hr. unfold arch, rat_next.
    assert (r =? 0 = false) as Z by (apply N.eqb_neq; lia).
    rewrite Z, last_write_latest by now rewrite length_map.
    apply after_vs_latest. exact Hr. }
  split.
  - intros H r Hr. apply (Step r Hr). apply H. lia.
  - intros H r Hr. destruct (N.eq_dec r 0) as [->|NZ].
    + rewrite after_x0. reflexivity.
    + apply (Step r ltac:(lia)). apply H. lia.
Qed.
