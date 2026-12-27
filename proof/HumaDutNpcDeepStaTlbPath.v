From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
Module NpcDeepStaTlbPath.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice Select.
Section Lookup.
Variable targets:list point.
Definition samepoint (p q:point):= (fst p=?fst q) && (snd p=?snd q).
Fixpoint check f g t fs target :=
 match target with
 | None=>false
 | Some (k,i)=>match t with
   | Stop=>existsb (samepoint (k,i)) targets
   | Mux o w u l r a b=>
      (id o=?k) && (0<=?i) && (i<?w) && tapb f u 1 &&
      ok f g w l && ok f g w r &&
      lineb f o w false (VExprCond (tap_expr 1 u) (expr_of l) (expr_of r)) &&
      next (check f g a) fs (place u 0) true i l &&
      next (check f g b) fs (place u 0) false i r
   end end.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma cached ps qs t fs target:
 check (cache cells ps) (cache inputs qs) t fs target=check cell ext t fs target.
Proof.
 revert fs target. induction t as [|o w u l r a A b B];intros fs [[k i]|];try reflexivity.
 cbn [check]. rewrite (PtwDSolve.tap_eq ps),!(PtwDSolve.branch_eq ps qs).
 assert (C:forall x y z,lineb (cache cells ps) x y false z=lineb cell x y false z)
   by (intros;unfold lineb,cell;now rewrite cache_ok).
 rewrite C. unfold next. destruct l,r;now rewrite ?A,?B.
Qed.
Variable datum:bool.
Hypothesis match_bit:forall p,In p targets -> sense st p=datum.
Lemma live w i a fs p b fn : 0<=i<w -> ok cell ext w a=true -> holds st fs -> sense st p=b ->
 (forall fs point,holds st fs -> fn fs point=true -> readout st point=datum) ->
 next fn fs p b i a=true -> exists v,good d st w (expr_of a) v /\ Z.testbit v i=datum.
Proof.
 intros I A S E IH. unfold next. destruct (known fs p (negb b)) eqn:K.
 - pose proof (fact _ _ _ _ S K) as X. rewrite E in X;destruct b;discriminate.
 - destruct a as [x| |];try discriminate. intro T.
   cbn [ok] in A. rewrite andb_true_iff,Z.eqb_eq in A. destruct A as [V <-].
   apply valid_ok in V. exists (val st x). split;[exact (evaluate _ _ _ H V)|].
   rewrite (at_bit _ _ _ V I). refine (IH _ _ _ T). rewrite <- E. now apply more.
Qed.
Lemma sound t fs point : holds st fs -> check cell ext t fs point=true -> readout st point=datum.
Proof.
 revert fs point. induction t as [|o w u l r a A b B];intros fs [[k i]|] S;try discriminate.
 - cbn [check]. intro T. apply existsb_exists in T as [[p j] [X E]].
   unfold samepoint in E. rewrite andb_true_iff,!Z.eqb_eq in E.
   change (k=p /\ i=j) in E. destruct E as [-> ->]. exact (match_bit _ X).
 - cbn [check]. rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt.
   intros [[[[[[[[<- I] J] G] L] R] T] X] Y].
   pose proof (ctrl _ _ H _ (tap_ok _ _ G)) as U0.
   assert (W:exists v, good d st w (op o) v /\ Z.testbit v i=datum).
   { destruct (sense st (place u 0)) eqn:E.
     - destruct (live _ _ _ _ _ _ _ (conj I J) L S E A X) as [v [[V D] M]].
       destruct (defined _ _ H U _ _ R) as [f F].
       exists v. split;[|exact M]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity.
     - destruct (live _ _ _ _ _ _ _ (conj I J) R S E B Y) as [v [[V D] M]].
       destruct (defined _ _ H U _ _ L) as [f F].
       exists v. split;[|exact M]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity. }
   destruct W as [v [P Q]]. change (Z.testbit (word st (id o)) i=datum).
   now rewrite (MatchFtqBus.same _ _ _ _ _ P).
Qed.
End Logic.
End Lookup.
End NpcDeepStaTlbPath.
