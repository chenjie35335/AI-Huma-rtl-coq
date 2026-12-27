From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutFrame HumaDutBus HumaDutCsrRoute HumaDutCsrSlots0
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4
  HumaDutCsrEvent HumaDutCsr HumaDutCsrAbsent HumaDutCsrPins HumaDutCsrAlias.
From Huma Require HumaCsrBank HumaEmbed.
Import Bus CsrRoute PhysicalEvent HumaCsrBank.
Module PhysicalCsr.
Definition registered j :=
  match j with
  | 27%nat => Some bank27
  | 28%nat => Some bank28
  | 32%nat => Some bank32
  | 33%nat => Some bank33
  | 34%nat => Some bank34
  | 35%nat => Some bank35
  | 37%nat => Some bank37
  | 38%nat => Some bank38
  | 39%nat => Some bank39
  | 40%nat => Some bank40
  | 41%nat => Some bank41
  | 42%nat => Some bank42
  | 43%nat => Some bank43
  | 45%nat => Some bank45
  | 46%nat => Some bank46
  | 47%nat => Some bank47
  | 48%nat => Some bank48
  | 52%nat => Some bank52
  | 53%nat => Some bank53
  | _ => None end.
Lemma validated j c : registered j = Some c -> wiring j c.
Proof.
  repeat first [discriminate | destruct j].
  all: intros A; inversion A; subst c.
  - exact pin27.
  - exact pin28.
  - exact pin32.
  - exact pin33.
  - exact pin34.
  - exact pin35.
  - exact pin37.
  - exact pin38.
  - exact pin39.
  - exact pin40.
  - exact pin41.
  - exact pin42.
  - exact pin43.
  - exact pin45.
  - exact pin46.
  - exact pin47.
  - exact pin48.
  - exact pin52.
  - exact pin53.
Qed.

(* The two fields read directly from the pre-state in the reference are
   automatic on all nonterminal lanes. A terminal lane requires stability
   of the corresponding two DUT snapshots. *)
Definition stable st i c := terminal st i = true -> word st (post c) = word st (pre c).
Theorem readonly start env snapshots k j c :
  DutTrace.legal start env snapshots k ->
  wiring j c -> (17 <= j <= 70)%nat -> spec c = pre c ->
  stable (fst (snapshots k)) (lane (env k)) c ->
  passes (fst (snapshots k)) j.
Proof.
  intros L W R Q S. apply (CsrRoute.on_trace _ _ _ _ _ _ L W R).
  unfold sampled. rewrite Q.
  assert (E : forall st k w x, DutTrace.signal st k w x -> DutTrace.signal st k w (word st k)).
  { intros st key w x H. unfold word. rewrite (proj2 H). exact H. }
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct W as (_ & _ & _ & (p & n & T) & _).
  destruct (Frame.typed _ _ H _ _ _ _ T) as [_ [x X]].
  destruct (terminal _ _) eqn:G; [rewrite (S G)|]; exact (E _ _ _ _ X).
Qed.
Theorem interior start env snapshots k :
  DutTrace.legal start env snapshots k ->
  terminal (fst (snapshots k)) (lane (env k)) = false ->
  passes (fst (snapshots k)) 28 /\ passes (fst (snapshots k)) 32.
Proof.
  intros L T. split.
  - apply (readonly _ _ _ _ _ _ L pin28 ltac:(lia) eq_refl). unfold stable. congruence.
  - apply (readonly _ _ _ _ _ _ L pin32 ltac:(lia) eq_refl). unfold stable. congruence.
Qed.

(* Physical transition hypotheses.  q is the actual pre-state CSR, and
   the DUT post-state is consulted only at the last valid slot. *)
Definition transition st i c :=
  exists q e, word st (pre c) = Z.of_N q /\ admissible e /\
    (if terminal st i then word st (post c) = Z.of_N (dut_post q e)
     else e = Hold) /\
    DutTrace.signal st (spec c) (Bus.width (bus c)) (Z.of_N (spec_post q e)).
Lemma transfer st i c :
  transition st i c ->
  DutTrace.signal st (spec c) (Bus.width (bus c)) (sampled st i c).
Proof.
  intros (q & e & Q & A & U & Y). unfold sampled. destruct (terminal st i).
  - now rewrite U,field_step by assumption.
  - subst e. rewrite Q. exact Y.
Qed.

(* A disabled reference CSR write also covers the addressed field. *)
Lemma disabled {d st} (F : Bank.Frame d st) off a ids :
  Absent.cone off a ids ->
  DutTrace.signal st 209125 1 0 ->
  Bank.low_word (d:=d) (st:=st) (node (nth 31 ids 0)).
Proof.
  unfold Absent.cone. cbn zeta.
  intro C. do 28 (apply proj2 in C).
  destruct C as (X & Y & Z0 & W). intro S.
  apply (Bank.both F _ _ _ _ _ _ W).
  - exact (Bank.avail F 160%nat 14%nat 208728 1 ltac:(vm_compute;split;reflexivity)).
  - reflexivity.
  - apply (Bank.both F _ _ _ _ _ _ Z0).
    + exact (Bank.avail F 105%nat 113%nat 104581 1 ltac:(vm_compute;split;reflexivity)).
    + apply (Bank.skip F _ _ _ _ _ _ Y).
      * exact (source_read F 191%nat 81%nat 209125 1 0 ltac:(vm_compute;split;reflexivity) S).
      * destruct (Bank.defined F 831%nat (371+off)%nat (nth 28 ids 0) 32
          ltac:(unfold Bank.typed; rewrite X; split;reflexivity)) as [v [_ V]].
        eexists; exact V.
      * reflexivity.
    + reflexivity.
Qed.
Definition supported st := forall j a, Unimplemented.address j = Some a ->
  DutTrace.signal st 216475 12 a -> DutTrace.signal st 209125 1 0.
Lemma absent start env snapshots k j a :
  DutTrace.legal start env snapshots k ->
  (17 <= j <= 70)%nat -> Unimplemented.address j = Some a ->
  supported (fst (snapshots k)) -> passes (fst (snapshots k)) j.
Proof.
  intros L R A D. destruct (Bank.from_trace _ _ _ _ L) as [d F].
  destruct (Bank.defined F 486%nat 294%nat 216475 12 ltac:(vm_compute;split;reflexivity))
    as [x [S _]].
  destruct (Z.eq_dec a x) as [-> | N].
  - destruct (Unimplemented.pins _ _ A) as (off & ids & key & p & n & r & g & v & C & _ & K & P).
    pose proof (disabled F _ _ _ C (D _ _ A S)) as Z0. rewrite K in Z0.
    pose proof (Bank.layout _ _ F j R) as M.
    apply (NS.observed _ _ _ (Bank.drivers _ _ F) (Bank.observer _ _ F) R M).
    unfold NS.layout in M. unfold port_observation. rewrite P in M |- *.
    split; [apply Bank.lookup; exact (proj1 M)|].
    intros _. unfold boundary,test,same.
    exists (Frame.bits 32 0), (Frame.bits 32 0).
    split; [reflexivity|split; [exact Z0|reflexivity]].
  - apply (Unimplemented.address_miss _ _ _ _ _ _ L A).
    intros [_ X]. destruct S as [_ Y]. rewrite Y in X. inversion X. congruence.
Qed.

Definition updates st i := forall j c, registered j = Some c ->
  if Z.eqb (spec c) (pre c) then stable st i c else transition st i c.
Definition contract st i :=
  PhysicalEvent.sources st /\ supported st /\ updates st i.

Lemma regular start env snapshots k j c :
  DutTrace.legal start env snapshots k ->
  (27 <= j <= 53)%nat -> registered j = Some c ->
  updates (fst (snapshots k)) (lane (env k)) ->
  passes (fst (snapshots k)) j.
Proof.
  intros L R P U. specialize (U j c P).
  pose proof (validated _ _ P) as W.
  destruct (Z.eqb_spec (spec c) (pre c)) as [E|E].
  - exact (readonly _ _ _ _ _ _ L W ltac:(lia) E U).
  - exact (CsrRoute.on_trace _ _ _ _ _ _ L W ltac:(lia) (transfer _ _ _ U)).
Qed.
Lemma classify j : (27 <= j <= 61)%nat ->
  HumaEmbed.fixed_id j \/
  (exists a, Unimplemented.address j = Some a) \/
  (exists i c, (27 <= i <= 53)%nat /\ registered i = Some c /\
               (i=j \/ In (i,j) CsrAlias.pairs)).
Proof.
  intro R. do 27 (destruct j; [lia|]).
  do 35 (destruct j; [
    first [left; unfold HumaEmbed.fixed_id; lia
          |right;left;eexists;reflexivity
          |right;right;match goal with R0 : (27 <= ?j <= 61)%nat |- _ =>
              exists j; eexists; split; [lia|split;[reflexivity|left;reflexivity]] end
          |right;right;exists 33%nat, bank33;split;[lia|split;[reflexivity|right;unfold CsrAlias.pairs;cbn;tauto]]
          |right;right;exists 38%nat, bank38;split;[lia|split;[reflexivity|right;unfold CsrAlias.pairs;cbn;tauto]]
          |right;right;exists 37%nat, bank37;split;[lia|split;[reflexivity|right;unfold CsrAlias.pairs;cbn;tauto]]]
    |]). lia.
Qed.
Theorem trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  (PhysicalGuard.active (fst (snapshots k)) ->
    contract (fst (snapshots k)) (lane (env k))) ->
  forall j, (25 <= j <= 61)%nat -> passes (fst (snapshots k)) j.
Proof.
  intros L C j R. apply (when_active _ _ _ _ j L ltac:(lia)). intro Act.
  destruct (C Act) as [E [A U]].
  destruct (le_dec j 26).
  - exact (PhysicalEvent.trace _ _ _ _ L (fun _ => E) j ltac:(lia)).
  - destruct (classify j ltac:(lia)) as [F|[[a P]|(i & c & I & P & B)]].
    + exact (HumaEmbed.identity_ports _ _ _ _ j L F).
    + exact (absent _ _ _ _ j a L ltac:(lia) P A).
    + pose proof (regular _ _ _ _ _ _ L I P U) as V.
      destruct B as [-> | B]; [exact V|].
      exact (proj1 (CsrAlias.aliases _ _ _ _ _ _ L B) V).
Qed.
End PhysicalCsr.
Print Assumptions PhysicalCsr.trace.
