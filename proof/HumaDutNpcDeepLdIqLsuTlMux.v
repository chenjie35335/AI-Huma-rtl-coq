From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutRobFlags.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuDataPins.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlPins HumaDutNpcDeepLdIqLsuFault.
Module NpcDeepLdIqLsuTlMux.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs NpcDeepLdIqLsuTlPins.
Local Opaque tap NpcDeepLdIqLsuDataPins.port.
Definition target st q i:=flag st (id (need (line1 i))) && (index st i=?q).
Definition field33 st q i:=StqWrite.cut (word st (id (tap q i 0))) 33 1.
Section Run.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma compare i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (tap q i 2)) (index st i=?q).
Proof.
 intro I. destruct (wires q i Q I) as (_&_&D&_).
 destruct (verified _ I) as [[_ [_ [W _]]] _]. change (proper 6 (entry (line1 i))) in W.
 destruct (good_tap _ _ H 6 _ ltac:(lia) W) as [X V].
 set (x:=pick st 6 (entry (line1 i))) in *. change (0<=q<2^6) in Q.
 unfold index. fold x. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold test. destruct (q =? 0) eqn:R.
 - apply Z.eqb_eq in R. subst q.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? 0)))) =
     value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? q mod 2^6)))) =
     value 1 (Z.b2z (x =? q))).
   rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Q). destruct (x =? q);reflexivity.
Qed.
Lemma gate i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (tap q i 1)) (target st q i).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&A&_&C&_).
 destruct (verified i I) as (_&_&_&_&V&B&_&_&_&_&N&_).
 pose proof (RobFlags.bit_at _ _ H _ V) as X. pose proof (RobFlags.bit_at _ _ H _ B) as Y.
 unfold target. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ N X Y)).
 exact (logical _ _ H _ _ _ _ _ C (logical _ _ H _ _ _ _ _ A X Y) (compare i I)).
Qed.
Lemma mux i:(14<=i<18)%nat ->
 field33 st q i=if target st q i then word st (id (fault (line1 i))) else
 (if Nat.eqb i 14 then 0 else field33 st q (i-1)).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&_&_&_&D).
 destruct (payload i I) as (Y&W&F).
 pose proof (ArbBus.evaluate _ _ _ H Y) as X. rewrite W in X.
 assert (U:Select.good d st 35 (prior q i) (if Nat.eqb i 14 then 0 else word st (id (tap q (i-1) 0)))).
 { unfold prior. destruct (Nat.eqb_spec i 14);[split;[lia|reflexivity]|].
   destruct (wires q (i-1)%nat Q ltac:(lia)) as (_&_&_&_&D1).
   exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D1)). }
 unfold field33. rewrite (ExLoadResponse.conditional _ _ H _ 35 _ _ _ _ _ _ ltac:(lia) D (gate i I) X U).
 destruct (target _ _ _).
 - exact (ArbBus.slice _ _ _ 33 1 _ H Y ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) F).
 - destruct (Nat.eqb i 14);reflexivity.
Qed.
Lemma last i:(14<=i<18)%nat -> target st q i=true ->
 flag st (id (fault (line1 i)))=true ->
 (forall l,(i<l<18)%nat -> target st q l=false) ->
 NpcDeepLdIqLsuFault.incoming st q=1.
Proof.
 intros I A B T.
 assert (P:forall j,(i<=j<18)%nat -> field33 st q j=1).
 { induction j as [|j IH];intros R;[lia|]. rewrite (mux (S j) ltac:(lia)).
   destruct (Nat.eq_dec i (S j)) as [<-|E].
   - rewrite A. exact (proj1 (Z.eqb_eq _ _) B).
   - rewrite (T (S j) ltac:(lia)), (proj2 (Nat.eqb_neq (S j) 14) ltac:(lia)). replace (S j-1)%nat with j by lia. apply IH;lia. }
 pose proof (P 17%nat ltac:(lia)) as Z. unfold field33 in Z. rewrite (proj1 (wires _ _ Q I)) in Z. exact Z.
Qed.
End Run.
End NpcDeepLdIqLsuTlMux.
