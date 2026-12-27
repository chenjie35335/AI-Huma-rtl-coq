From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaGprSelect Require Import Verification.
From Huma Require Import HumaGpr.
Import ListNotations SZNotations SignalIds.
Open Scope Z_scope.

Definition field z w : Value := HMapBits #{z, w, false}.
Definition stimulate z : State := HMapStr [(req, field z 8)].
Definition initial_frame z : IFF := (stimulate z, HMapEmpty).
Definition solved z sel a : IFF :=
  (HMapStr [(req, field z 8); (onehot, field sel 8); (any, field a 1)], HMapEmpty).
Definition check_frame (s : trsOk IFF) z sel a :=
  match s with
  | Sret (HMapStr [(req, HMapBits #{z',8,false}); (onehot, HMapBits #{x',8,false});
                   (any, HMapBits #{a',1,false})], HMapEmpty) =>
       (z' =? z) && (x' =? sel) && (a' =? a)
  | _ => false
  end.
Lemma check_frame_ok s z x a :
  check_frame s z x a = true -> s = Sret (solved z x a).
Proof.
  unfold check_frame.
  repeat match goal with
  | |- context [match ?v with _ => _ end] => destruct v; try discriminate
  end.
  rewrite !andb_true_iff, !Z.eqb_eq.
  intros [[-> ->] ->]. reflexivity.
Qed.
Definition request bs := Z.of_N (pack bs).
Definition selected bs := Z.of_N (first_set (pack bs)).
Definition present bs := Z.b2z (existsb (fun b => b) bs).
Definition target bs := solved (request bs) (selected bs) (present bs).
Definition check_request bs :=
  check_frame (generated_evaluator (initial_frame (request bs)))
              (request bs) (selected bs) (present bs) &&
  check_frame (generated_evaluator (target bs))
              (request bs) (selected bs) (present bs).

Lemma run_select bs : length bs = 8%nat ->
  generated_evaluator (initial_frame (request bs)) = Sret (target bs) /\
  generated_evaluator (target bs) = Sret (target bs).
Proof.
  intro L.
  pose proof (check_masks_spec 8 check_request (ltac:(vm_compute; reflexivity)) bs L) as H.
  unfold check_request in H. apply andb_true_iff in H as [A B].
  split; apply check_frame_ok; assumption.
Qed.

Theorem selector_lfp bs snapshot : length bs = 8%nat ->
  (LFP (hupds (hfilter generated_inputs (stimulate (request bs))) HMapEmpty, HMapEmpty)
       generated_evaluator snapshot <-> snapshot = target bs).
Proof.
  intro L. destruct (run_select bs L) as [Init Fix].
  change (LFP (initial_frame (request bs)) generated_evaluator snapshot <-> snapshot = target bs).
  split.
  - intros [Chain Stop]. induction Chain as [|s t C IH Step].
    + rewrite Init in Stop. now inversion Stop.
    + assert (Paths : forall u, chain (initial_frame (request bs)) generated_evaluator u ->
                u = initial_frame (request bs) \/ u = target bs).
      { intros u Ch. induction Ch as [|v w Ch IH' S]; [now left|].
        destruct IH' as [->| ->]; [rewrite Init in S|rewrite Fix in S]; now right; inversion S. }
      destruct (Paths s C) as [->| ->]; [rewrite Init in Step|rewrite Fix in Step]; now inversion Step.
  - intros ->. split; [eapply chain_step; [constructor|exact Init]|exact Fix].
Qed.

Definition in_range bs :=
  ((0 <=? request bs) && (request bs <? 256)) &&
  ((0 <=? selected bs) && (selected bs <? 256)) &&
  ((0 <=? present bs) && (present bs <? 2)).

Theorem selector_cycle bs snapshot : length bs = 8%nat ->
  (generated_cycle (stimulate (request bs)) HMapEmpty snapshot <-> snapshot = target bs).
Proof.
  intro L. unfold generated_cycle. rewrite selector_lfp by assumption.
  split; [tauto|]. intros ->. split; [reflexivity|].
  pose proof (check_masks_spec 8 in_range (ltac:(vm_compute; reflexivity)) bs L) as H.
  unfold in_range in H. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in H.
  intros id width [E|[E|[E|[]]]]; inversion E; subst.
  - exists #{request bs,8,false}. repeat split; try reflexivity; simpl; lia.
  - exists #{selected bs,8,false}. repeat split; try reflexivity; simpl; lia.
  - exists #{present bs,1,false}. repeat split; try reflexivity; simpl; lia.
Qed.

(* The committed architectural RAT tag from the generated selector and
   the downstream AND-OR mux, in terms of the latest visible write. *)
Theorem selector_latest ps old snapshot :
  length ps = 8%nat ->
  generated_cycle (stimulate (request (map active ps))) HMapEmpty snapshot ->
  exists bits flag,
    sfind onehot (fst snapshot) = Sret (HMapBits bits) /\
    sfind any (fst snapshot) = Sret (HMapBits flag) /\
    (if (zof flag =? 1) then mux (Z.to_N (zof bits)) ps else old)
      = LatestVisibleWrite.latest write (fun t => t) old ps.
Proof.
  intro L. rewrite selector_cycle by now rewrite length_map. intros ->.
  exists #{selected (map active ps),8,false}, #{present (map active ps),1,false}.
  split; [reflexivity|]. split; [reflexivity|].
  cbn [zof selected]. unfold selected, present. rewrite N2Z.id.
  rewrite <- last_write_latest by assumption. unfold last_write.
  destruct (existsb (fun b => b) (map active ps)); reflexivity.
Qed.
Print Assumptions selector_latest.
