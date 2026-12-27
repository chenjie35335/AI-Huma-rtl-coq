From Coq Require Import List ZArith Bool.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutStateNextPlan
  HumaDutStateNextHistory HumaDutStateNextRefine HumaDutStateNextTag
  HumaDutLoadCore HumaDutReadZero HumaDutPrfBank HumaDutPrfEdge HumaDutStateNextStep HumaDutPrfUpdate HumaDutDest HumaDutPrf LatestVisibleWrite.
From HumaDut Require Import HumaCircuit.
Module StateNextCondition.
Import StateNextRat StateNextPlan StateNextHistory StateNextRefine StateNextStep.
Local Open Scope Z_scope.
Definition hit prev r i := Dest.write prev i && (Dest.dest prev i mod 32 =? r).
Definition winner prev r := find (hit prev r) (newest 8).
(* An unchanged nonzero physical mapping can lose its old value only
   if a physical register write actually targets the selected row. *)
Definition writing prev row := LoadLogic.flag prev (ReadZero.id (PrfEdge.enable row)).
Definition touched prev a :=
  a <> 0 /\ nth (Z.to_nat a) (map (writing prev) PrfUpdate.rows) false = true.

Lemma changed prev a :
  PrfBank.architectural prev a <> PrfUpdate.read prev a -> touched prev a.
Proof.
  unfold PrfBank.architectural,PrfBank.read,PrfUpdate.read,touched.
  destruct (a =? 0) eqn:E;[intro F;exfalso;apply F;reflexivity|].
  rewrite PrfUpdate.layout. intro M. split;[now apply Z.eqb_neq|].
  revert M. generalize (Z.to_nat a) as n. generalize PrfUpdate.rows as l.
  induction l as [|row l IH];intros [|n] M;try (exfalso;apply M;reflexivity).
  - cbn [map nth] in *. unfold PrfEdge.update in M. unfold writing.
    destruct (LoadLogic.flag _ _);[reflexivity|exfalso;apply M;reflexivity].
  - exact (IH n M).
Qed.

Definition missed prev c r :=
  let a := rename prev r in
  match winner prev r with
  | Some i => Prf.preg prev i <> a /\ PrfUpdate.result prev i <> PrfUpdate.read prev a
  | None => (physical prev c <> a \/ touched prev a) /\ lookup prev c <> PrfUpdate.read prev a
  end.
Definition conflict prev := exists y, In y paths /\ missed prev (snd y) (regno (fst y)).

Lemma search prev r old l :
  latest (selected prev r) (fun x=>x) old l =
  match find (hit prev r) l with
  | Some i => PrfUpdate.result prev i
  | None => old
  end.
Proof.
  induction l as [|i l IH];[reflexivity|].
  cbn [find latest]. rewrite IH. unfold selected at 1. fold (hit prev r i).
  destruct (hit prev r i);reflexivity.
Qed.

Lemma mismatch_iff start env snapshots j y :
  DutTrace.legal start env snapshots (S j) -> In y paths ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (mismatch prev st (snd y) (regno (fst y)) <-> missed prev (snd y) (regno (fst y))).
Proof.
  intros L I. cbv zeta. unfold mismatch,missed,winner.
  rewrite (physical_next _ _ _ _ y L I),search.
  destruct (find _ _) as [i|];split.
  - intro M. split;[|exact M]. intro E. apply M. unfold PrfUpdate.result. now rewrite E.
  - intros [_ M];exact M.
  - intro M. split;[|exact M].
    destruct (Z.eq_dec (physical (fst (snapshots j)) (snd y))
      (rename (fst (snapshots j)) (regno (fst y)))) as [E|N];[right|now left].
    apply changed. unfold lookup in M. now rewrite E in M.
  - intros [_ M];exact M.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S t = j -> DutTrace.signal (env t) reset_n_id 1 1 ->
      ~ conflict (fst (snapshots t))).
Proof.
  intro L. rewrite (StateNextRefine.on_trace _ _ _ _ L).
  split;intros H U t E R [y [I M]];subst j;apply (H U t eq_refl R);exists y;split;[exact I| |exact I|].
  - exact (proj2 (mismatch_iff _ _ _ _ y L I) M).
  - exact (proj1 (mismatch_iff _ _ _ _ y L I) M).
Qed.
End StateNextCondition.
