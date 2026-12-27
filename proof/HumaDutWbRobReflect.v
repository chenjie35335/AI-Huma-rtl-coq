From Coq Require Import List ZArith Bool.
From HumaDut Require Import HumaRTLIL.
From Pfv Require Import Lang.Syntax.
From Huma Require Import HumaNative HumaDutReadZero HumaDutWbRobMask HumaDutArbBus
 HumaDutWbRobRest HumaDutStore HumaDutFrame HumaDutBus HumaDutRobDoneIndex HumaDutWbRobPending.
Import ListNotations NativeStore Frame Bus ReadZero WbRobMask WbRobRest.
#[local] Existing Instance RV.ids.
Local Open Scope Z_scope.
Module WbRobReflect.
Definition eql (x y:VPriLiteral) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition eqop (x y:VBinOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCond a b c,VExprCond p q r => same a p && same b q && same c r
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
Definition shape_b (f:lookup_fn) l w :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u _ None _) => (j =? id l) && (u =? w)
  | _ => false end.
Lemma shape_ok f l w : shape_b f l w=true -> shape f l w.
Proof.
  unfold shape_b,shape. destruct (f _ _) as [[j u c [a|] e]|];try discriminate.
  now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Definition drives_b (f:lookup_fn) l w e :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && same x (RV.resize w e)
  | _ => false end.
Lemma drives_ok f l w e : drives_b f l w e=true -> eqn_at f l w e.
Proof.
  unfold drives_b,eqn_at. destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition source_eq (x y:source) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition link_eq (x y:link) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition field_eq (x y:option (option tap)) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition four_b f y :=
  shape_b f (a y) 1 && shape_b f (b y) 1 && shape_b f (c y) 1 && shape_b f (e y) 1.
Definition path_b f before u :=
  let s := port u in let m := filter_bits u in let g := change_en u in
  shape_b f g 1 && shape_b f m 3 &&
  drives_b f (cleared s) 3 (VExprBinOp VBinBAnd (upper (Next before)) (op m)) &&
  four_b f (updated s) &&
  drives_b f (out s) 7 (VExprCond (op g) (union (cleared s) (updated s)) (op before)).
Lemma path_ok f before u : path_b f before u = true -> WbRobRest.path f before u.
Proof.
  unfold path_b, WbRobRest.path, four_b, four. rewrite !andb_true_iff.
  intros [[[[A B] C] [[[D E] F] G]] H].
  repeat split;auto using shape_ok,drives_ok.
Qed.
Fixpoint later_b f before us z :=
  match us with [] => if link_eq before z then true else false
  | u::vs => path_b f before u && later_b f (out (port u)) vs z end.
Lemma later_ok f before us z : later_b f before us z = true -> later f before us z.
Proof.
  revert before. induction us;intros before;cbn [later later_b].
  - destruct (link_eq _ _);congruence.
  - rewrite andb_true_iff. intros [A B]. auto using path_ok.
Qed.
Fixpoint valid_b f b :=
  match b with
  | ArbBus.Zero n => 0 <? n
  | ArbBus.Wire n x => (0 <? n) && (match offset x with None => true | _ => false end) &&
      (size x =? n) && shape_b f (L (key x) (Bus.page x) (Bus.index x)) n
  | ArbBus.Cat l r => valid_b f l && valid_b f r && (0 <? ArbBus.width l) &&
      (0 <? ArbBus.width r) && (ArbBus.width r <? 2^32)
  end.
Lemma valid_ok f b : valid_b f b = true -> valid f b.
Proof.
  induction b as [n|n x|l A r B];cbn [valid valid_b];rewrite ?andb_true_iff,?Z.ltb_lt,?Z.eqb_eq.
  - auto.
  - destruct (offset x); intros [[[C D] E] F];try discriminate. auto using shape_ok.
  - intros [[[[C D] E] F] G]. auto 6.
Qed.
Definition dest_b (f:lookup_fn) t :=
  match f (ReadZero.page (dest t)) (idx (dest t)) with
  | Some (RV.Eqn j u true None x) =>
      (j =? id (dest t)) && (u =? 3) && same x (RV.resize 3 (tap_expr 3 (slice t)))
  | _ => false end.
Lemma dest_ok f t : dest_b f t=true ->
  f (ReadZero.page (dest t)) (idx (dest t)) =
     Some (RV.Eqn (id (dest t)) 3 true None (RV.resize 3 (tap_expr 3 (slice t)))).
Proof.
  unfold dest_b. destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition verified_b f n t :=
  (if source_eq (WbRobPending.endpoint n) (Next (first t)) then true else false) &&
  shape_b f (first t) 7 && later_b f (first t) (suffix t) (last7 t) &&
  valid_b f (packed t) && (ArbBus.width (packed t) =? 146) &&
  (if field_eq (ArbBus.field (packed t) 12 7) (Some (Some (tapped (last7 t) 7)))
   then true else false) &&
  shape_b f (alloc t) 1 && shape_b f (fresh t) 146 &&
  drives_b f (merged t) 146 (VExprCond (op (alloc t)) (op (fresh t)) (ArbBus.expr (packed t))) &&
  drives_b f (gated t) 146 (keep 146 (op (merged t))) &&
  (id (dest t) =? RobIndex.phy_idx n) && dest_b f t.
Lemma verified_ok f n t : verified_b f n t=true -> WbRobRest.verified f n t.
Proof.
  unfold verified_b, WbRobRest.verified.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[[[[[[A B] C] D] E] F] G] H] I] J] K] M].
  destruct (source_eq _ _);try discriminate. destruct (field_eq _ _);try discriminate.
  repeat split;auto using shape_ok,later_ok,valid_ok,drives_ok,dest_ok.
Qed.
Fixpoint table_b f n ts :=
  match ts with [] => true | t::us => verified_b f n t && table_b f (S n) us end.
Lemma table_ok f n ts : table_b f n ts=true -> WbRobRest.table f n ts.
Proof.
  revert n. induction ts;intros n;cbn [table_b WbRobRest.table];auto.
  rewrite andb_true_iff. intros [A B]. auto using verified_ok.
Qed.
End WbRobReflect.
