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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutWbBase HumaDutWbSelect.
Import Result.
From Huma Require Import HumaDutResultGraph.
Module ResultCheck.
Import Graph.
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
 | VExprCond a b c,VExprCond p q r => same a p && same b q && same c r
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
  match f (pg l) (ix l) with
  | Some (RV.Eqn j u false None x) => (j =? id l) && (u =? w) && same x (RV.resize w e)
  | _ => false end.
Lemma drives_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof.
  unfold drives_b,drives. rewrite cache_ok.
  destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition atw_b (f:lookup_fn) p w :=
  match f (pg p) (ix p) with
  | Some (RV.Eqn j u _ None _) => (j =? id p) && (u =? w)
  | _ => false end.
Lemma atw_ok ks p w : atw_b (cache ks) p w=true -> atw p w.
Proof.
  unfold atw_b,atw,located. rewrite cache_ok.
  destruct (row_at cells _ _) as [[j u b [a|] y]|];try discriminate.
  now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Definition wire_b f gate ls s l :=
  match cmd s with
  | Hold => atw_b f (out l) 32
  | Promote n => same (bank_expr l) (bank_expr (atlane n ls))
  | Write v n =>
    let old := bank_expr (atlane n ls) in
    drives_b f (aux l) 32 (choose gate (lowExpr v) old) &&
    drives_b f (out l) 32 (VExprCond (node 98359) (refpin (aux l)) old)
  | Branch g m n =>
    drives_b f (out l) 32 (choose g (bank_expr (atlane m ls)) (bank_expr (atlane n ls)))
  end.
Lemma wire_ok ks gate ls s l : wire_b (cache ks) gate ls s l=true -> wiring gate ls s l.
Proof.
  unfold wire_b,wiring. destruct (cmd s);try apply (atw_ok ks);try apply sound;
    try apply (drives_ok ks).
  rewrite andb_true_iff. intros [A B]. exact (conj (drives_ok _ _ _ _ A) (drives_ok _ _ _ _ B)).
Qed.
Fixpoint check f gate xs ls :=
  match xs,ls with
  | [],[] => true
  | s::ss,l::ll => wire_b f gate ll s l && check f gate ss ll
  | _,_ => false end.
Lemma check_ok ks gate xs ls : check (cache ks) gate xs ls=true -> connected gate xs ls.
Proof.
  revert ls. induction xs;intros [|l ls];cbn [check connected];try discriminate;auto.
  rewrite andb_true_iff. intros [A B]. split;[exact (wire_ok _ _ _ _ _ A)|now apply IHxs].
Qed.
Definition audit f i gate xs ls :=
  drives_b f gate 1 (test (RV.lit 5 i) (node 225341)) && check f gate xs ls &&
  same (bank_expr (atlane 0 ls)) (node (WbSelect.next_id i)).
Lemma cert ks i gate xs ls : audit (cache ks) i gate xs ls=true -> verified i gate xs ls.
Proof.
  unfold audit. rewrite !andb_true_iff. intros [[A B] C].
  exact (conj (drives_ok _ _ _ _ A) (conj (check_ok _ _ _ _ B) (sound _ _ C))).
Qed.
End ResultCheck.
