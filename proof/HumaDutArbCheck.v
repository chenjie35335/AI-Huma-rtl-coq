From Coq Require Import List ZArith Bool Lia PrimString.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Pfv Require Import Lang.Syntax.
From Huma Require Import HumaNative HumaDutReadZero HumaDutPrfEdge HumaDutPrfUpdate
 HumaDutArb HumaDutFrame HumaDutBus.
Import ListNotations ReadZero Frame Bus PrfEdge Arb.
#[local] Existing Instance RV.ids.
Local Open Scope Z_scope.
Module ArbCheck.
Definition lookup_fn := nat -> nat -> option RV.equation.
Local Notation net := (row_at cells).
Definition db := list (option (list RV.equation)).
Fixpoint decode (mask:list bool) (ps:list PrimString.string): db :=
  match mask,ps with
  | k::ks,p::pt => (if k then RV.decode p else None)::decode ks pt
  | _,_ => []
  end.
Lemma agrees m ps p es : nth_error (decode m ps) p = Some (Some es) ->
  exists s, nth_error ps p=Some s /\ RV.decode s=Some es.
Proof.
  revert ps p. induction m as [|b bs IH]; intros [|a ps] [|p]; cbn [decode nth_error]; try discriminate.
  - destruct b; [|discriminate]. intro E. inversion E. now exists a.
  - apply IH.
Qed.
Definition cache m : lookup_fn :=
  let c := decode m cells in
  fun p i => match nth_error c p with Some (Some es) => nth_error es i | _=> net p i end.
Lemma cache_ok m p i : cache m p i = net p i.
Proof.
  unfold cache. destruct (nth_error (decode m cells) p) as [[es|]|] eqn:E;try reflexivity.
  destruct (agrees _ _ _ _ E) as (s & A & B). unfold row_at. now rewrite A,B.
Qed.
Definition eq_unary (x y:VUniOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition eql (x y:VPriLiteral) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition eqop (x y:VBinOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprUniOp k a,VExprUniOp j b => if eq_unary k j then same a b else false
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if eqop op op' then same a p && same b q else false
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition drives_b (f:lookup_fn) l w e :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && same x (RV.resize w e)
  | _ => false end.
Lemma drives_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof.
  unfold drives_b,drives. rewrite cache_ok.
  destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition link_eq (x y:link) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition stage_b f a c p :=
  drives_b f (cmp p) 1 (tag_test a c) &&
  drives_b f (gate p) 1 (la (tap_expr 1 (wen c)) (op (cmp p))) &&
  drives_b f (masked p) 32 (VExprBinOp VBinBAnd (op (payload c)) (fill (op (gate p)))).
Definition combine_b f p tl :=
  match tl with
  | [] => if link_eq (total p) (masked p) then true else false
  | _ => drives_b f (total p) 32 (VExprBinOp VBinBOr (op (head tl)) (op (masked p)))
  end.
Fixpoint chain_b f a cs ps :=
  match cs,ps with
  | [],[] => true
  | c::rest,p::tl => stage_b f a c p && combine_b f p tl && chain_b f a rest tl
  | _,_ => false end.
Lemma chain_ok ks a cs ps : chain_b (cache ks) a cs ps = true -> chain a cs ps.
Proof.
  revert ps. induction cs as [|c cs IH];intros [|p ps];cbn [chain_b chain];try discriminate;auto.
  unfold stage_b. rewrite !andb_true_iff. intros [[[[A B] C] D] E].
  split; [exact (conj (drives_ok _ _ _ _ A) (conj (drives_ok _ _ _ _ B) (drives_ok _ _ _ _ C))) |].
  split;[|now apply IH].
  destruct ps;cbn [combine_b combine] in *.
  - destruct (link_eq _ _);congruence.
  - exact (drives_ok _ _ _ _ D).
Qed.
Definition wiring_b f a r ps :=
  drives_b f (enable r) 1 (enabled ps) &&
  (if link_eq (data r) (head ps) then true else false) &&
  chain_b f a ports ps.
Definition row f n ps := match nth_error PrfUpdate.rows n with
  | Some r => wiring_b f (Z.of_nat n) r ps | None => false end.
Lemma cert ks n ps :
  (match nth_error PrfUpdate.rows n with
   | Some r => wiring_b (cache ks) (Z.of_nat n) r ps | None => false end) = true ->
  exists r, nth_error PrfUpdate.rows n = Some r /\ wiring (Z.of_nat n) r ps.
Proof.
  destruct (nth_error PrfUpdate.rows n) as [r|];try discriminate.
  unfold wiring_b. rewrite !andb_true_iff. intros [[A B] C].
  destruct (link_eq _ _) as [E|];try discriminate. exists r. split;[reflexivity|].
  exact (conj (drives_ok _ _ _ _ A) (conj E (chain_ok _ _ _ _ C))).
Qed.
Definition batch f n a b c d :=
  row f n a && row f (S n) b && row f (S (S n)) c && row f (S (S (S n))) d.
Definition verified n ps :=
  exists r, nth_error PrfUpdate.rows n = Some r /\ wiring (Z.of_nat n) r ps.
Lemma certify ks n a b c d :
  batch (cache ks) n a b c d = true ->
  verified n a /\ verified (S n) b /\ verified (S (S n)) c /\ verified (S (S (S n))) d.
Proof.
  unfold batch. rewrite !andb_true_iff. intros [[[A B] C] D].
  exact (conj (cert ks n a A) (conj (cert ks (S n) b B)
         (conj (cert ks (S (S n)) c C) (cert ks (S (S (S n))) d D)))).
Qed.
End ArbCheck.
