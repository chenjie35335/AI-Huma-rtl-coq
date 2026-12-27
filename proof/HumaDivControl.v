(* RV32 exu_iter_ctl + div_unit control contract. The cancel input denotes
   flush && (all-ones mask || intersecting mask). No assumptions on its
   history, competing issue enables, or when a completed result is consumed. *)
From Stdlib Require Import ZArith Bool List Lia.
From Huma Require Import HumaDiv HumaDivStep.
Import ListNotations Divider NativeDivision.
Local Open Scope Z_scope.
Module DivControl.
Definition tag := (Z * Z * bool)%type. (* ROB index, physical tag, dest_en *)
Record request := Req {
  lhs : Z; rhs : Z; signed : bool; rem_op : bool; destination : tag
}.
Definition valid u := 0 <= lhs u < 2^32 /\ 0 <= rhs u < 2^32.
Definition initial_data u := (0,mag (signed u) (lhs u)).
Definition denominator u := mag (signed u) (rhs u).
Record payload := Payload {
  dest : tag; dvs : Z; select_rem : bool; neg_r : bool; neg_q : bool
}.
Definition load u :=
  let sa := neg (signed u) (lhs u) in
  let sb := neg (signed u) (rhs u) in
  Payload (destination u) (denominator u) (rem_op u) sa
          (xorb sa sb && negb (rhs u =? 0)).
Record regs := Reg {
  busy : bool; cnt : nat; saved : payload; data : Z * Z
}.
Record ctrl := Drive {
  rst_n : bool; en : bool; consume : bool; cancel : bool; issue : request
}.
Definition live s c := busy s && negb (busy s && cancel c).
Definition complete s c := live s c && Nat.eqb (cnt s) 0.
Definition accept s c := en c && negb (live s c).
Definition advance s c := live s c && negb (Nat.eqb (cnt s) 0).
Definition busy_d s c := accept s c || (live s c && negb (consume c && complete s c)).
Definition cnt_d s c := if accept s c then 15%nat else Nat.pred (cnt s).
Definition payload_d s c := if accept s c then load (issue c) else saved s.
Definition in_data s c := if accept s c then initial_data (issue c) else data s.
Definition trans s c t :=
  if rst_n c then
    busy t = busy_d s c /\ cnt t = cnt_d s c /\ saved t = payload_d s c /\
    (if accept s c || advance s c then
       edges 1 (dvs (payload_d s c)) (in_data s c) (data t)
     else data t = data s)
  else busy t = false.

(* A busy unit owns an accepted request, its captured payload and exactly
   16 - cnt edges of the same division. *)
Definition invariant (log : list request) s := busy s = true ->
  exists u done,
    log = u :: tl log /\ valid u /\ saved s = load u /\
    (done + cnt s = 16)%nat /\
    edges done (denominator u) (initial_data u) (data s).
Definition push s c log := if rst_n c && accept s c then issue c :: log else log.

Lemma snoc n d st mid out :
  edges n d st mid -> edges 1 d mid out -> edges (S n) d st out.
Proof.
  induction n in st |- *.
  - intros -> E. exact E.
  - intros (a & b & A & B & Rest) E. exists a,b.
    exact (conj A (conj B (IHn b Rest E))).
Qed.

Lemma preserve log s c t :
  invariant log s -> valid (issue c) -> trans s c t -> invariant (push s c log) t.
Proof.
  intros Inv V. unfold trans, push.
  destruct (rst_n c) eqn:R; [|intros H B; congruence].
  intros (B & C & S & D) Busy.
  unfold busy_d,payload_d,cnt_d,in_data in B,C,S,D.
  destruct (accept s c) eqn:A.
  - exists (issue c),1%nat. split; [reflexivity|]. split; [assumption|].
    split; [exact S|]. split; [lia|exact D].
  - assert (L : live s c = true) by (rewrite Busy in B; destruct (live s c); [reflexivity|discriminate]).
    pose proof L as Busy'. unfold live in Busy'. apply andb_true_iff in Busy' as [Busy' _].
    destruct (Inv Busy') as (u & n & U & V' & Save & N & E).
    cbn [orb] in D. unfold advance in D. rewrite L, Save in D.
    destruct (cnt s) as [|k].
    + exists u,n. split; [exact U|]. split; [exact V'|].
      split; [congruence|]. split; [lia|]. now rewrite D.
    + exists u,(Datatypes.S n). split; [exact U|]. split; [exact V'|].
      split; [congruence|]. split; [lia|]. exact (snoc _ _ _ _ _ E D).
Qed.
Definition answer s :=
  if select_rem (saved s)
  then fix_sign (neg_r (saved s)) (fst (data s))
  else fix_sign (neg_q (saved s)) (snd (data s)).
Definition expected u :=
  let v := reference (signed u) (lhs u) (rhs u) in
    if rem_op u then fst v else snd v.
Lemma payload_result s u :
  saved s = load u -> outputs (signed u) (lhs u) (rhs u) (data s) =
  reference (signed u) (lhs u) (rhs u) -> answer s = expected u.
Proof.
  intros P Result. unfold answer, expected. rewrite P, <- Result.
  destruct (data s). reflexivity.
Qed.

Section History.
Variables (state : nat -> regs) (drive : nat -> ctrl).
Hypothesis idle : busy (state O) = false.
Hypothesis inputs : forall j, valid (issue (drive j)).
Hypothesis clocks : forall j, trans (state j) (drive j) (state (S j)).
Fixpoint accepted (j : nat) :=
  match j with
  | O => []
  | S k => push (state k) (drive k) (accepted k)
  end.
Lemma history j : invariant (accepted j) (state j).
Proof.
  induction j as [|j IH]; [intros H; congruence|].
  exact (preserve _ _ _ _ IH (inputs j) (clocks j)).
Qed.

Theorem completed j : complete (state j) (drive j) = true ->
  exists u older, accepted j = u::older /\
    dest (saved (state j)) = destination u /\ answer (state j) = expected u.
Proof.
  unfold complete,live. rewrite !andb_true_iff,Nat.eqb_eq. intros [[B _] C].
  destruct (history j B) as (u & n & U & [X Y] & P & N & E).
  exists u,(tl (accepted j)). split; [exact U|]. split; [now rewrite P|].
  apply payload_result; [exact P|].
  replace n with 16%nat in E by lia.
  destruct (active_edges_refine (signed u) (lhs u) (rhs u) X Y) as (out & _ & Unique & Spec).
  rewrite (Unique _ E). exact Spec.
Qed.

(* The accept edge performs the first two steps. No competing en or
   consume can preempt the remaining fifteen edges before completion. *)
Lemma latency j n :
  rst_n (drive j) = true -> accept (state j) (drive j) = true ->
  (n < 16)%nat ->
  (forall m, (0 < m <= n)%nat -> rst_n (drive (j+m)%nat) = true /\ cancel (drive (j+m)%nat) = false) ->
  busy (state (j+S n)%nat) = true /\ (cnt (state (j+S n)%nat) + n = 15)%nat.
Proof.
  intros R A. induction n as [|n IH]; intros Small Clean.
  - pose proof (clocks j) as H. unfold trans in H. rewrite R in H.
    destruct H as [B [C _]]. unfold busy_d, cnt_d in B,C.
    rewrite A in B,C. replace (j+1)%nat with (S j) by lia. split; [exact B|lia].
  - destruct (IH ltac:(lia) ltac:(intros; apply Clean; lia)) as [B C].
    destruct (Clean (S n) ltac:(lia)) as [R' K].
    pose proof (clocks (j+S n)%nat) as H. unfold trans in H. rewrite R' in H.
    destruct H as [Busy [Count _]].
    assert (Nz : Nat.eqb (cnt (state (j+S n)%nat)) 0 = false) by (apply Nat.eqb_neq; lia).
    unfold busy_d, cnt_d, accept, complete, live in Busy,Count. rewrite B,K in Busy,Count.
    rewrite Nz in Busy. cbn [negb andb orb] in Busy,Count. rewrite !andb_false_r in Busy.
    rewrite Nat.add_succ_r. split; [exact Busy|].
    rewrite Count. rewrite andb_false_r. cbn. lia.
Qed.
Theorem complete_at j k :
  rst_n (drive j) = true -> accept (state j) (drive j) = true ->
  (0 < k <= 16)%nat ->
  (forall m, (0 < m <= k)%nat -> rst_n (drive (j+m)%nat) = true /\ cancel (drive (j+m)%nat) = false) ->
  (complete (state (j+k)%nat) (drive (j+k)%nat) = true <-> k = 16%nat).
Proof.
  intros R A H P. destruct k as [|n]; [lia|].
  destruct (latency j n R A ltac:(lia) ltac:(intros; apply P; lia)) as [B C].
  unfold complete,live. rewrite B, (proj2 (P (S n) ltac:(lia))). cbn [negb andb].
  rewrite Nat.eqb_eq. lia.
Qed.
End History.
End DivControl.
Print Assumptions DivControl.completed.
