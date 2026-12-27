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
Module PipelineDataPath.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice Select.
Section Lookup.
Variable leaf:facts -> point -> point -> bool.
Definition edge (fn:facts->option point->option point->bool) fs p b i j a :=
 if known fs p (negb b) then true else
 match a with Live x=>fn ((p,b)::fs) (origin x i) (origin x j)|_=>false end.
Fixpoint check f g t fs target other :=
 match target,other with
 | Some (k,i),Some (h,j)=>match t with
   | Stop=>leaf fs (k,i) (h,j)
   | Mux o w u l r a b=>
      (id o=?k) && (id o=?h) && (0<=?i) && (i<?w) && (0<=?j) && (j<?w) && tapb f u 1 &&
      ok f g w l && ok f g w r &&
      lineb f o w false (VExprCond (tap_expr 1 u) (expr_of l) (expr_of r)) &&
      edge (check f g a) fs (place u 0) true i j l &&
      edge (check f g b) fs (place u 0) false i j r
   end
 | _,_=>false end.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma cached ps qs t fs target other:
 check (cache cells ps) (cache inputs qs) t fs target other=check cell ext t fs target other.
Proof.
 revert fs target other. induction t as [|o w u l r a A b B];intros fs [[k i]|] [[h j]|];try reflexivity.
 cbn [check]. rewrite (PtwDSolve.tap_eq ps),!(PtwDSolve.branch_eq ps qs).
 assert (C:forall x y z,lineb (cache cells ps) x y false z=lineb cell x y false z)
   by (intros;unfold lineb,cell;now rewrite cache_ok).
 rewrite C. unfold edge. destruct l,r;now rewrite ?A,?B.
Qed.
Variable datum:bool.
Hypothesis match_bit:forall fs p q,holds st fs -> leaf fs p q=true -> sense st p=true -> sense st q=datum.
Lemma live w i j a fs p b fn : 0<=i<w -> 0<=j<w -> ok cell ext w a=true -> holds st fs -> sense st p=b ->
 (forall fs point other,holds st fs -> fn fs point other=true -> readout st point=true -> readout st other=datum) ->
 edge fn fs p b i j a=true -> exists v,good d st w (expr_of a) v /\ (Z.testbit v i=true -> Z.testbit v j=datum).
Proof.
 intros I J A S E IH. unfold edge. destruct (known fs p (negb b)) eqn:K.
 - pose proof (fact _ _ _ _ S K) as X. rewrite E in X;destruct b;discriminate.
 - destruct a as [x| |];try discriminate. intro T.
   cbn [ok] in A. rewrite andb_true_iff,Z.eqb_eq in A. destruct A as [V <-].
   apply valid_ok in V. exists (val st x). split;[exact (evaluate _ _ _ H V)|].
   rewrite (at_bit _ _ _ V I),(at_bit _ _ _ V J). refine (IH _ _ _ _ T). rewrite <- E. now apply more.
Qed.
Lemma sound t fs point other : holds st fs -> check cell ext t fs point other=true -> readout st point=true -> readout st other=datum.
Proof.
 revert fs point other. induction t as [|o w u l r a A b B];intros fs [[k i]|] [[h j]|] S;try discriminate.
 - apply (match_bit _ _ _ S).
 - cbn [check]. rewrite !andb_true_iff,!Z.eqb_eq,!Z.leb_le,!Z.ltb_lt.
   intros [[[[[[[[[[[<- <-] I] J] M] N] G] L] R] T] X] Y].
   pose proof (ctrl _ _ H _ (tap_ok _ _ G)) as U0.
   assert (W:exists v, good d st w (op o) v /\ (Z.testbit v i=true -> Z.testbit v j=datum)).
   { destruct (sense st (place u 0)) eqn:E.
     - destruct (live _ _ _ _ _ _ _ _ (conj I J) (conj M N) L S E A X) as [v [[V D] P]].
       destruct (defined _ _ H U _ _ R) as [f F].
       exists v. split;[|exact P]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity.
     - destruct (live _ _ _ _ _ _ _ _ (conj I J) (conj M N) R S E B Y) as [v [[V D] P]].
       destruct (defined _ _ H U _ _ L) as [f F].
       exists v. split;[|exact P]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity. }
   destruct W as [v [P Q]]. change (Z.testbit (word st (id o)) i=true -> Z.testbit (word st (id o)) j=datum).
   now rewrite (MatchFtqBus.same _ _ _ _ _ P).
Qed.
End Logic.
End Lookup.
End PipelineDataPath.
