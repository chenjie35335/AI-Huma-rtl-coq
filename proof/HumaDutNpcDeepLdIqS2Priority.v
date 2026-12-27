From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutGuard HumaDutEdge HumaDutReadRoute
 HumaDutPipelineWriteDcl HumaDutPipelineWriteFeedback.
Import HumaNative.

From Huma Require Import HumaDutPipelineRetryPins HumaDutPipelineRetryCompare.

From Huma Require Import HumaDutShiftCheck HumaDutPipelineRetryRoute HumaDutNpcDeepLdIqS2Winner.
From Huma Require Import HumaDutNpcDeepLdIqS2Bank.
Module NpcDeepLdIqS2Priority.
Import NpcDeepLdIqS2Bank.
Import PipelineRetryPins PipelineWriteFeedback NpcDeepLdIqS2Winner.

Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma equal k w e f x y :
  drives k 1 (VExprBinOp VBinEq e f) ->
  Select.good d st w e x -> Select.good d st w f y -> PhysicalGuard.read d st (id k) (x =? y).
Proof.
  intros T [X A] [Y C]. apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma blocked i n:(14<=i<18)%nat -> (n<3)%nat ->
 let j:=other i n in
 flag st (id (block (at_ i n)))=(flag st (id (request (wires j))) && (NpcDeepLdIqS2Bank.bank st j =? NpcDeepLdIqS2Bank.bank st i) &&
  (negb (lit_ st j) && lit_ st i || (Nat.ltb j i && Bool.eqb (lit_ st j) (lit_ st i)))).
Proof.
 intros I N. cbv zeta.
 pose proof (PipelineRetryCompare.verified i n I ltac:(lia)) as F. unfold checks in F. cbv zeta in F.
 rewrite !andb_true_iff in F. destruct F as [[[[[[A B] T] D] G] X] Y].
 apply ShiftCheck.width_ok in A,B,T. apply ShiftCheck.drive_ok in G,X.
 pose proof (wires_ok _ _ I N) as (P&Q&E&R).
 assert (J:(14<=other i n<18)%nat) by (unfold other;destruct (Nat.ltb (n+14) i);lia).
 destruct (PipelineWriteFeedback.verify _ J) as (_&W&_).
 pose proof (logical _ _ H _ _ _ _ _ R (tap_bit _ _ H _ _ _ (width_of _ _ _ W))
   (equal _ _ _ _ _ _ E (Bus.good_tap _ _ H 4 _ ltac:(lia) Q)
    (Bus.good_tap _ _ H 4 _ ltac:(lia) P))) as U.
 pose proof (NpcDeepLdIqS2Bank.compare _ _ H _ _ _ _ I J A B X (or_introl eq_refl)) as V.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ X)) as Z0. rewrite V in Z0.
 destruct (Nat.ltb (other i n) i) eqn:C.
 - apply andb_prop in Y as [L M]. apply ShiftCheck.drive_ok in L,M.
   pose proof (NpcDeepLdIqS2Bank.compare _ _ H _ _ _ _ I J A B L (or_intror eq_refl)) as V1.
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ L)) as Z1. rewrite V1 in Z1.
   exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G U (PipelineRetryRoute.combine _ _ H _ _ _ _ _ M Z0 Z1))).
 - apply Z.eqb_eq in Y.
   assert (P0:PhysicalGuard.read d st (id (cmp (at_ i n))) (negb (lit_ st (other i n)) && lit_ st i)) by (rewrite Y;exact Z0).
   rewrite andb_false_l,orb_false_r. exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G U P0)).
Qed.
Lemma beats i j:(14<=i<18)%nat -> (14<=j<18)%nat -> i<>j -> winner st i -> winner st j ->
 NpcDeepLdIqS2Bank.bank st i=NpcDeepLdIqS2Bank.bank st j ->
 (negb (lit_ st j) && lit_ st i || (Nat.ltb j i && Bool.eqb (lit_ st j) (lit_ st i)))=false.
Proof.
 intros I J E F [G _] B.
 assert (K:exists n,(n<3)%nat /\ other i n=j).
 { unfold other. destruct (Nat.lt_ge_cases j i).
   - exists (j-14)%nat. rewrite (proj2 (Nat.ltb_lt (j-14+14) i) ltac:(lia)). lia.
   - exists (j-15)%nat. rewrite (proj2 (Nat.ltb_ge (j-15+14) i) ltac:(lia)). lia. }
 destruct K as (n&N&K). pose proof (pass _ _ H i n I ltac:(lia) F) as D.
 rewrite (blocked i n I N),K,G,B,Z.eqb_refl in D. exact D.
Qed.
Lemma distinct i j:(14<=i<18)%nat -> (14<=j<18)%nat -> i<>j -> winner st i -> winner st j ->
 NpcDeepLdIqS2Bank.bank st i<>NpcDeepLdIqS2Bank.bank st j.
Proof.
 intros I J E F G B. pose proof (beats i j I J E F G B) as U.
 pose proof (beats j i J I (not_eq_sym E) G F (eq_sym B)) as V.
 destruct (lit_ st j),(lit_ st i);cbn [negb Bool.eqb andb orb] in U,V;try discriminate;
 rewrite andb_true_r in U,V;apply Nat.ltb_ge in U,V;lia.
Qed.
End Run.
Theorem separate init env s j i l q q':DutTrace.legal init env s (S j) ->
 (14<=i<18)%nat -> (14<=l<18)%nat -> i<>l ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineWriteDcl.returned (fst(s(S j))) q' l ->
 NpcDeepLdIqS2Bank.bank (fst(s j)) i<>NpcDeepLdIqS2Bank.bank (fst(s j)) l.
Proof.
 intros L I U E R S0.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (distinct _ _ H i l I U E (proj2 (proj2 (source _ _ _ _ _ _ L I R)))
                                 (proj2 (proj2 (source _ _ _ _ _ _ L U S0)))).
Qed.
End NpcDeepLdIqS2Priority.
