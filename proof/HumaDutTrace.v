(* The joined SoC and the checker operate on the same active edge. The
   assertion ports are observations, never preconditions of a legal run. *)
From Coq Require Import List ZArith.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.

Module DutTrace.
Definition signal (s : State) (id w : Z) (v : Z) :=
  0 <= v < 2^w /\
  sfind id s = Sret (HMapBits {| zof := v; szof := w; snof := false |}).

Definition defined (s : State) (e : RV.equation) :=
  match RV.address e with
  | None => exists v, signal s (RV.lhs e) (RV.width e) v
  | Some _ => exists a, sfind (RV.lhs e) s = Sret a /\
      forall i, 0 <= i < 4096 ->
      exists v, 0 <= v < 2^(RV.width e) /\
        hselect a {| zof := i; szof := 12; snof := false |} =
        HMapBits {| zof := v; szof := RV.width e; snof := false |}
  end.
Definition guarded (s : State) (p : Z * Z) :=
  signal s (fst p) 1 1 -> signal s (snd p) 1 1.
Definition safe (s : State) := Forall (guarded s) assert_ports.

Section Model.
Variable m : @VModuleDecl Z.
Variables ins outs rows : list RV.equation.
Definition regs := filter RV.clocked rows.
Definition evaluate := trsVModuleDecl_IFF (declsVModuleDecl m) fmapEmpty HMapEmpty fmapEmpty m.
Definition cycle (i r : State) (t : IFF) :=
  LFP (hupds (hfilter (map RV.lhs ins) i) r, HMapEmpty) evaluate t /\
  Forall (defined (fst t)) rows /\ Forall (defined (fst t)) outs.

Variable start_state : State.
Variable env : nat -> State.
Variable snapshots : nat -> IFF.
Fixpoint state_at (k : nat) : State :=
  match k with
  | O => hfilter (map RV.lhs regs) start_state
  | S j => hfilter (map RV.lhs regs) (hupds (state_at j) (snd (snapshots j)))
  end.
Definition sample j :=
  Forall (defined (env j)) ins /\
  cycle (env j) (state_at j) (snapshots j) /\
  Forall (guarded (fst (snapshots j))) assume_ports.
Definition prefix (k : nat) :=
  Forall (defined start_state) regs /\ signal (env O) reset_n_id 1 0 /\
  forall j, (j <= k)%nat -> sample j.

Lemma prefix_induction (I : nat -> Prop) :
    (prefix O -> I O) ->
    (forall j, prefix (S j) -> I j -> I (S j)) ->
    forall k, prefix k -> I k.
Proof.
  intros base step k; induction k as [|k IH]; [exact base |].
  intro H. apply step; [exact H |]. apply IH.
  destruct H as [Hinit [Hreset Htrace]].
  split; [exact Hinit |]. split; [exact Hreset |].
  intros j Hle. apply Htrace. apply Nat.le_trans with k; auto.
Qed.

Lemma step_from_lfp j : sample j ->
    evaluate (snapshots j) = Sret (snapshots j).
Proof. intros [_ [[[_ fixed] _] _]]. exact fixed. Qed.

Lemma assertion_lift (I : nat -> Prop) :
    (prefix O -> I O) ->
    (forall j, prefix (S j) -> I j -> I (S j)) ->
    (forall j, sample j -> I j -> forall en pred, In (en,pred) assert_ports ->
        signal (fst (snapshots j)) en 1 1 -> signal (fst (snapshots j)) pred 1 1) ->
    forall k, prefix k -> safe (fst (snapshots k)).
Proof.
  intros base step gate k H.
  apply Forall_forall. intros [en pred] Hin.
  exact (gate k (proj2 (proj2 H) k (Nat.le_refl k))
           (prefix_induction I base step k H) en pred Hin).
Qed.
End Model.

Definition legal start_state env snapshots k :=
  exists m ins outs rows,
    generated_module = Some m /\ unpack_pages inputs = Some ins /\
    unpack_pages outputs = Some outs /\ unpack_pages cells = Some rows /\
    prefix m ins outs rows start_state env snapshots k.
Definition all_assertions :=
  forall start_state env snapshots k,
    legal start_state env snapshots k -> safe (fst (snapshots k)).
End DutTrace.
