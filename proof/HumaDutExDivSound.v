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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape HumaStoreChecker.
Module ExDivSound.
Import ExDivZero ArbBus ExDivShape.
Section Circuit.
Variables (d st after:State) (m:store) (rst:bool).
Hypotheses (C:consistent m) (H:observed d st) (U:DutEdge.updates d st after)
 (Reset:rd d st 2=value 1 (Z.b2z rst)).
Lemma eval m' w l : consistent m' -> match_wire m' w l=true ->
 valid l /\ width l=w /\ Select.good d st w (expr l) (val st l).
Proof.
 intros K T. unfold match_wire in T. rewrite andb_true_iff,Z.eqb_eq in T.
 destruct T as [A <-]. pose proof (good _ _ K A) as B.
 exact (conj B (conj eq_refl (evaluate _ _ _ H B))).
Qed.
Lemma guard_bit g: (g=?2) || well m 1 (refpin m g None)=true ->
 exists b, PhysicalGuard.read d st g b /\ (g=2 -> b=rst).
Proof.
 intro E. destruct (g=?2) eqn:Q.
 - apply Z.eqb_eq in Q. subst. exists rst. auto.
 - apply Z.eqb_neq in Q. cbn [orb] in E.
   destruct (proper_ok _ _ _ C E) as [L R].
   unfold refpin in L,R. destruct (get m g) as [[[p n] e]|];cbn [Bus.page index key size offset] in L,R.
   + rewrite R in L. exists (flag st g). split;[exact (tap_bit _ _ H _ _ _ L)|congruence].
   + discriminate.
Qed.
Lemma evaluate_check f reset w i a :
 holds st f -> (reset=true -> rst=false) -> 0<=i<w -> check m f reset w i a=true ->
 exists x, Select.good d st w (render a) x /\ Z.testbit x i=false.
Proof.
 intros F Z0 I T. destruct a as [b l r|g l r|x];cbn [check render] in *;
   rewrite !andb_true_iff in T.
 - destruct T as [[[L R] X] Y].
   destruct (eval _ _ _ C L) as [A [W [S P]]].
   destruct (eval _ _ _ C R) as [D [V [K Q]]].
   pose proof (clear_ok _ _ _ i F A ltac:(lia) X) as B.
   destruct b.
   + exists (Z.land (val st l) (val st r)). split;[split|].
     * exact (HumaStoreChecker.bitwise_bounded Z.land andb _ _ w Z.land_spec eq_refl ltac:(lia) S K).
     * unfold ev in *. cbn [evalExpr]. rewrite P,Q.
       change (value (Z.max w w) (Z.land ((val st l mod 2^w) mod 2^(Z.max w w))
         ((val st r mod 2^w) mod 2^(Z.max w w))) = value w (Z.land (val st l) (val st r))).
       rewrite Z.max_id,!(Z.mod_small _ _ S),!(Z.mod_small _ _ K);reflexivity.
     * rewrite Z.land_spec,B;reflexivity.
   + exists (Z.lor (val st l) (val st r)). split;[split|].
     * exact (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ w Z.lor_spec eq_refl ltac:(lia) S K).
     * unfold ev in *. cbn [evalExpr]. rewrite P,Q.
       change (value (Z.max w w) (Z.lor ((val st l mod 2^w) mod 2^(Z.max w w))
         ((val st r mod 2^w) mod 2^(Z.max w w))) = value w (Z.lor (val st l) (val st r))).
       rewrite Z.max_id,!(Z.mod_small _ _ S),!(Z.mod_small _ _ K);reflexivity.
     * rewrite Z.lor_spec,B. exact (clear_ok _ _ _ i F D ltac:(lia) Y).
 - destruct T as [[[[L R] G] X] Y].
   destruct (eval _ _ _ C L) as [A [W [S P]]].
   destruct (eval _ _ _ C R) as [D [V [K Q]]].
   destruct (guard_bit _ G) as [b [E J]].
   exists (if b then val st l else val st r). split;[split|].
   + destruct b;assumption.
   + unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
     unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in E. rewrite E.
     destruct b;reflexivity.
   + destruct b.
     * apply orb_true_iff in X as [T|T].
       -- rewrite andb_true_iff,Z.eqb_eq in T. destruct T as [T M]. specialize (J M);specialize (Z0 T);congruence.
       -- exact (clear_ok _ _ _ i F A ltac:(lia) T).
     * exact (clear_ok _ _ _ i F D ltac:(lia) Y).
 - destruct T as [X Y]. destruct (eval _ _ _ C X) as [A [W S]].
   exists (val st x). exact (conj S (clear_ok _ _ _ i F A ltac:(lia) Y)).
Qed.
Lemma sound f reset isff k i :
 holds st f -> (reset=true -> rst=false) -> certified m f reset isff k i=true ->
 Z.testbit (Bus.word (if isff then after else st) k) i=false.
Proof.
 intros F Z0. unfold certified. destruct (get m k) as [[[p n] [j w b a rhs]]|] eqn:E;try discriminate.
 destruct a;try discriminate. intros T. rewrite !andb_true_iff,Bool.eqb_true_iff,Z.leb_le,Z.ltb_lt in T.
 destruct T as [[[[-> I] L] K] S].
 destruct (evaluate_check _ _ _ _ _ F Z0 (conj I L) K) as [v [[B A] X]].
 destruct (C _ _ _ _ E) as [D G]. cbn [RV.lhs] in G. subst j.
 pose proof (same_ok _ _ S) as Y. rewrite Y in D.
 pose proof (Pack.resize_same d st w _ _ ltac:(lia) B A) as M.
 destruct isff.
 - unfold Bus.word.
   pose proof (U _ _ _ D eq_refl eq_refl _ M) as R. cbn [RV.lhs] in R. rewrite R. exact X.
 - pose proof (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) D eq_refl
     (proj1 (lookup _ _ H _ _ _ D)) M) as R.
   cbn [RV.lhs] in R. unfold Bus.word. rewrite R. exact X.
Qed.
End Circuit.
End ExDivSound.
