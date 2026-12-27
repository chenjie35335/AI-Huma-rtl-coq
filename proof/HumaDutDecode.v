(* Every stored page must decode. This audit checks the presence of a
   VerilRocq AST, independently of the fixed-point execution obligations. *)
From Coq Require Import List ZArith PrimString.
From Pfv Require Import Lang.Syntax.
From HumaDut Require Import HumaRTLIL.
Import ListNotations.
Definition valid_page p :=
  match RV.decode p with Some (_ :: _) => true | _ => false end.

Lemma decoded_list ps : forallb valid_page ps = true ->
  exists es, unpack_pages ps = Some es /\ (ps <> [] -> es <> []).
Proof.
  induction ps as [|p ps IH].
  - intros _. exists []. split; [reflexivity|congruence].
  - cbn [forallb]. rewrite Bool.andb_true_iff. intros [H Hs].
    destruct (IH Hs) as [es [E _]].
    unfold valid_page in H. destruct (RV.decode p) as [[|e more]|] eqn:D;
      try discriminate.
    exists ((e :: more) ++ es). split; [|discriminate].
    unfold unpack_pages in *. cbn [fold_right]. rewrite D, E. reflexivity.
Qed.

Lemma add_pages_exist clk ps rest : forallb valid_page ps = true ->
  exists body, fold_right (RV.add_page clk) (Some rest) ps = Some body.
Proof.
  induction ps as [|p ps IH].
  - intros _. exists rest. reflexivity.
  - cbn [forallb]. rewrite Bool.andb_true_iff. intros [H Hs].
    destruct (IH Hs) as [tail E]. unfold valid_page in H.
    destruct (RV.decode p) as [[|e more]|] eqn:D; try discriminate.
    cbn [fold_right]. rewrite E. unfold RV.add_page at 1. rewrite D.
    eexists. reflexivity.
Qed.

Theorem decode_sound clk ins outs rows :
  forallb valid_page ins = true -> forallb valid_page outs = true ->
  forallb valid_page rows = true -> outs <> [] ->
  exists m, packed_circuit clk ins outs rows = Some m.
Proof.
  intros Hi Ho Hr nonempty.
  destruct (decoded_list ins Hi) as [i [I _]].
  destruct (decoded_list outs Ho) as [o [O H]].
  unfold packed_circuit. rewrite I, O. specialize (H nonempty).
  destruct o as [|h tl]; [contradiction|].
  unfold RV.circuit.
  match goal with
  | |- context [fold_right (RV.add_page clk) (Some ?tail) rows] =>
    destruct (add_pages_exist clk rows tail Hr) as [body E]; rewrite E
  end.
  eexists. reflexivity.
Qed.
