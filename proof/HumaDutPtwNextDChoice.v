From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutMatchDiagTrace
  HumaDutStqWrite HumaDutRobFlags.
From Huma Require Import HumaDutPtwNextDPaths.
Module PtwDChoice.
Import ArbBus PtwDrobCheck PtwDPaths Select.
Inductive arm:=Live (b:bus)|Free (l:link)|One.
Definition expr_of a := match a with Live b=>expr b|Free l=>op l|One=>RV.lit 1 1 end.
Definition ok f g w a := match a with
 | Live b=>validb f b && (width b=?w)
 | Free l=>inputb g l
 | One=>w=?1 end.
Definition facts := list (point*bool).
Definition holds st (fs:facts) := forall p b, In (p,b) fs -> sense st p=b.
Definition known (fs:facts) (p:point) (b:bool):= existsb
 (fun a => (fst (fst a)=?fst p) && (snd (fst a)=?snd p) && Bool.eqb (snd a) b) fs.
Lemma fact st fs p b : holds st fs -> known fs p b=true -> sense st p=b.
Proof.
 intros H K. apply existsb_exists in K as [[[x y] v] [I A]]. cbn in A.
 rewrite !andb_true_iff,!Z.eqb_eq,Bool.eqb_true_iff in A. destruct A as [[-> ->] ->].
 destruct p. exact (H _ _ I).
Qed.
Lemma more st fs p : holds st fs -> holds st ((p,sense st p)::fs).
Proof.
 intros H x b [T|I];[inversion T;reflexivity|exact (H _ _ I)].
Qed.
Inductive path :=
| Stop
| Mux (o:link) (w:Z) (g:tap) (l r:arm) (t f:path).
Definition next (fn:facts->option point->bool) fs p b i a :=
 if known fs p (negb b) then true else
 match a with Live x=>fn ((p,b)::fs) (origin x i)|_=>false end.
Fixpoint check f g t fs target :=
 match target with
 | None=>true
 | Some (k,i)=>match t with
   | Stop=>known fs (k,i) false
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
Lemma defined w a : ok cell ext w a=true -> exists v,ev d st (expr_of a)=Sret v.
Proof.
 destruct a as [b|l|];cbn [ok expr_of].
 - rewrite andb_true_iff. intros [V _]. eexists. exact (proj2 (evaluate _ _ _ H (valid_ok _ V))).
 - intro I. exact (U _ _ _ (input_ok _ I)).
 - intros. eexists. reflexivity.
Qed.
Lemma live w i a fs p b fn : 0<=i<w -> ok cell ext w a=true -> holds st fs -> sense st p=b ->
 (forall fs point,holds st fs -> fn fs point=true -> readout st point=false) ->
 next fn fs p b i a=true -> exists v,good d st w (expr_of a) v /\ Z.testbit v i=false.
Proof.
 intros I A S E IH. unfold next. destruct (known fs p (negb b)) eqn:K.
 - pose proof (fact _ _ _ _ S K) as X. rewrite E in X;destruct b;discriminate.
 - destruct a as [x| |];try discriminate. intro T.
   cbn [ok] in A. rewrite andb_true_iff,Z.eqb_eq in A. destruct A as [V <-].
   apply valid_ok in V. exists (val st x). split;[exact (evaluate _ _ _ H V)|].
   rewrite (at_bit _ _ _ V I). refine (IH _ _ _ T). rewrite <- E. now apply more.
Qed.
Lemma sound t fs point : holds st fs -> check cell ext t fs point=true -> readout st point=false.
Proof.
 revert fs point. induction t as [|o w u l r a A b B];intros fs [[k i]|] S;try reflexivity.
 - exact (fact st fs (k,i) false S).
 - cbn [check]. rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt.
   intros [[[[[[[[<- I] J] G] L] R] T] X] Y].
   pose proof (ctrl _ _ H _ (tap_ok _ _ G)) as U0.
   assert (W:exists v, good d st w (op o) v /\ Z.testbit v i=false).
   { destruct (sense st (place u 0)) eqn:E.
     - destruct (live _ _ _ _ _ _ _ (conj I J) L S E A X) as [v [[V D] M]].
       destruct (defined _ _ R) as [f F].
       exists v. split;[|exact M]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity.
     - destruct (live _ _ _ _ _ _ _ (conj I J) R S E B Y) as [v [[V D] M]].
       destruct (defined _ _ L) as [f F].
       exists v. split;[|exact M]. split;[exact V|]. apply (compute _ _ H _ _ _ _ _ _ (line_ok _ _ _ _ _ T)).
       apply Pack.resize_same;[lia|exact V|]. unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U0,D,F. reflexivity. }
   destruct W as [v [P Q]]. change (Z.testbit (word st (id o)) i=false).
   now rewrite (MatchFtqBus.same _ _ _ _ _ P).
Qed.
End Logic.
End PtwDChoice.
