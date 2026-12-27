From Coq Require Import List ZArith Bool Lia.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Pfv Require Import Lang.Syntax.
From Huma Require Import HumaNative HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutFrame.
Import ListNotations ReadZero WbRob WbRobLine Frame.
#[local] Existing Instance RV.ids.
Local Open Scope Z_scope.
Module WbRobRowsCheck.
(* Only pages holding comparators and pulses need decoding. Unknown pages
   use the original lookup, preserving equality on all inputs. *)
Definition lookup_fn := nat -> nat -> option RV.equation.
Definition decode (p:nat) := match nth_error cells p with
  | Some page => match RV.decode page with Some rs => rs | None => [] end
  | None => [] end.
Definition cache ps : lookup_fn :=
  let decoded := map (fun p => (Z.of_nat p,decode p)) ps in
  fun p n => match find (fun q => Z.of_nat p =? fst q) decoded with
             | Some (_,xs) => nth_error xs n | None => row_at cells p n end.
Lemma cache_ok ps p n : cache ps p n = row_at cells p n.
Proof.
  unfold cache. destruct (find _ _) as [[i xs]|] eqn:E; [|reflexivity].
  apply find_some in E as [I T]. apply in_map_iff in I as [q [A _]].
  inversion A. subst i xs. cbn in T. apply Z.eqb_eq in T. assert (p=q) by lia. subst q.
  unfold decode,row_at. destruct (nth_error cells p) as [s|]; [destruct (RV.decode s)|];
    try reflexivity; destruct n;reflexivity.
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
Fixpoint check f w n ls :=
  match ls with
  | [] => true
  | p::ps => drives_b f (cmp p) 1 (expr w n) &&
             drives_b f (pulse p) 1 (la (op (completion w)) (op (cmp p))) &&
             check f w (n+1) ps
  end.
Lemma check_ok ps w n ls : check (cache ps) w n ls = true -> verifies w n ls.
Proof.
  revert n. induction ls;intros n;cbn [check verifies];auto.
  rewrite !andb_true_iff. intros [[A B] C]. split.
  - exact (conj (drives_ok _ _ _ _ A) (drives_ok _ _ _ _ B)).
  - now apply IHls.
Qed.
Lemma cert ps w ls :
  Nat.eqb (length ls) 128 && check (cache ps) w 0 ls = true -> WbRobLine.valid w ls.
Proof.
  rewrite andb_true_iff,Nat.eqb_eq. intros [A B]. exact (conj A (check_ok _ _ _ _ B)).
Qed.
End WbRobRowsCheck.
