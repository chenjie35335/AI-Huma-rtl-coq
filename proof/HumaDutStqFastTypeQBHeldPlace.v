From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout HumaDutGprIqOrder
 HumaDutGprIqExclusive.

From Huma Require Import HumaDutGprIqExclusive HumaDutPtwNextOneHot HumaDutGprIqOrder
 HumaDutGprIqOneHot HumaDutMatchFtqLogic.

Module StqFastTypeQBHeldPlace.
Import GprIqLayout MatchFtqBus GprIqExclusive.
Definition inv l:=nth l [L 17212 524 526; L 17219 539 849; L 17225 573 406; L 17231 619 332; L 17238 642 853; L 17245 743 257; L 17252 765 201] (L 0 0 0).
Lemma cert l : (l<7)%nat -> GprIqOneHot.circuit (free l) (inv l) (mask l) (chosen l).
Proof. intro I. do 7 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<7)%nat ->
 let x:=word st (id (free l)) in
 word st (id (chosen l))=Z.land x ((-x) mod 2^64).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B&C).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (inv l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (node (id (free l)))) x
     (conj W (Pack.resize_same d st 64 (node (id (free l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (mask l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) (node (id (free l))) _ _ _ (conj W V) Y))).
Qed.

Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Lemma marked_selected p i : (p<7)%nat -> (i<64)%nat -> pick st 1 (put i p)=1 ->
 let x:=word st (id (free p)) in Z.testbit x (Z.of_nat i)=true /\ Z.testbit (-x) (Z.of_nat i)=true.
Proof.
 intros J I T x.
 change (bitSlice (word st (id (pin p))) (Z.of_nat i) (Z.of_nat i+1)=1) in T.
 pose proof (data _ _ p H J) as E.
 pose proof (proj2 (proj2 (proj2 (ports _ J)))) as [A _].
 pose proof (GprIqOrder.and_gate _ _ H _ _ _ _ _ A
   (GprIqOrder.get _ _ H _ (proj1 (ports p J))) (GprIqOrder.get _ _ H _ (proj1 (proj2 (ports p J))))) as S.
 rewrite (same _ _ _ _ _ S) in E.
 apply Z.eqb_eq in T. rewrite Reclaim.extract,(same _ _ _ _ _ (GprIqOrder.sent _ _ H p J)), Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _]. rewrite E,Z.land_spec,Z.mod_pow2_bits_low in T by lia.
 exact (proj1 (andb_true_iff _ _) T).
Qed.
Lemma unique p i j : (p<7)%nat -> (i<64)%nat -> (j<64)%nat ->
 pick st 1 (put i p)=1 -> pick st 1 (put j p)=1 -> i=j.
Proof.
 intros P I J T U. destruct (marked_selected _ _ P I T) as [A B]. destruct (marked_selected _ _ P J U) as [C D].
 destruct (Nat.lt_trichotomy i j) as [L|[E|L]].
 - pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) C D). congruence.
 - exact E.
 - pose proof (PtwOneHot.least _ (Z.of_nat j) (Z.of_nat i) ltac:(lia) A B). congruence.
Qed.
End Step.
End StqFastTypeQBHeldPlace.
