From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.
Module PipelineWriteWinner.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid NpcDeepLdIqLsuPairs PipelineWritePriority.
Local Opaque tap.
Definition target st q i:=valid st i && (address st i=?q).
Definition code st i:=StqWrite.cut (word st (id (packet (line i)))) 9 3.
Definition action st q i:=StqWrite.cut (word st (id (tap q i 0))) 12 3.
Section Run.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma compare i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (tap q i 2)) (address st i=?q).
Proof.
 intro I. destruct (wires q i Q I) as (_&D&_).
 destruct (payload _ I) as (_&_&W).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [X V].
 set (x:=word st (id (held (line1 i)))) in *. change (0<=q<2^6) in Q.
 unfold address. fold x. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold test. destruct (q =? 0) eqn:R.
 - apply Z.eqb_eq in R. subst q.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold op,node. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? 0)))) =
     value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold op,node. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? q mod 2^6)))) =
     value 1 (Z.b2z (x =? q))).
   rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Q). destruct (x =? q);reflexivity.
Qed.
Lemma gate i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (tap q i 1)) (target st q i).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&D&C&_).
 destruct (checked _ I) as [(_&A&_) _].
 exact (logical _ _ H _ _ _ _ _ C (tap_bit _ _ H _ _ _ A) (compare i I)).
Qed.
Lemma mux i:(14<=i<18)%nat ->
 action st q i=if target st q i then code st i else
 (if Nat.eqb i 14 then 0 else action st q (i-1)).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&_&_&D).
 destruct (payload i I) as (Y&W&_).
 pose proof (ArbBus.evaluate _ _ _ H Y) as X. rewrite W in X.
 assert (U:Select.good d st 15 (prior q i) (if Nat.eqb i 14 then 0 else word st (id (tap q (i-1) 0)))).
 { unfold prior. destruct (Nat.eqb_spec i 14);[split;[lia|reflexivity]|].
   destruct (wires q (i-1)%nat Q ltac:(lia)) as (_&_&_&D1).
   exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D1)). }
 unfold action. rewrite (ExLoadResponse.conditional _ _ H _ 15 _ _ _ _ _ _ ltac:(lia) D (gate i I) X U).
 destruct (target _ _ _).
 - cbv [bus_in ArbBus.val ArbBus.width]. rewrite StqWrite.cut_split by lia. reflexivity.
 - destruct (Nat.eqb i 14);reflexivity.
Qed.
Lemma chosen i:(14<=i<18)%nat -> PipelineWriteLaunch.wbd st q i ->
 target st q i=true /\ code st i=1.
Proof.
 intros I [F [E _]]. split.
 - unfold target. rewrite (active _ _ _ H I F),(PipelineWriteEvidence.location _ _ I),E,Z.eqb_refl. reflexivity.
 - destruct (checked i I) as [(G&A&_&_&U&Y&_&V) P]. rewrite <-P in F.
   pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) (tap_bit _ _ H _ _ _ G)) as Z.
   rewrite (ReadRoute.bit_value _ _ _ _ Z) in F. apply andb_prop in F as [X _].
   pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (request (line i))) (ReadZero.page (request (line i))) (idx (request (line i)))) 3 _ _ _ 1
      Y (good_tap _ _ H 3 (t (packet (line i)) 12 9) ltac:(lia) V) ltac:(split;[lia|reflexivity])) as M.
   cbn [Stq.id] in M. rewrite (ReadRoute.bit_value _ _ _ _ M) in X. exact (proj1 (Z.eqb_eq _ _) X).
Qed.
Lemma winner i j:(14<=i<=j /\ j<18)%nat -> PipelineWriteLaunch.wbd st q i ->
 action st q j=4 -> exists l,(i<l<=j)%nat /\ target st q l=true /\ code st l=4.
Proof.
 induction j as [|j IH];intros B W F;[lia|].
 rewrite (mux (S j) ltac:(lia)) in F.
 destruct (Nat.eq_dec i (S j)) as [->|].
 { destruct (chosen (S j) ltac:(lia) W) as [T C]. rewrite T,C in F. discriminate. }
 destruct (target st q (S j)) eqn:T;[exists (S j);split;[lia|auto]|].
 rewrite (proj2 (Nat.eqb_neq (S j) 14) ltac:(lia)) in F.
 replace (S j-1)%nat with j in F by lia.
 destruct (IH ltac:(lia) W F) as (l&U&Z). exists l. split;[lia|exact Z].
Qed.
End Run.
Import PipelineWriteEvidence PipelineWriteLaunch.
Theorem higher init env s p q i : DutTrace.legal init env s p -> 0<=q<64 ->
 mixed (fst(s p)) q -> (14<=i<18)%nat -> wbd (fst(s p)) q i ->
 exists l,(i<l<18)%nat /\ NpcDeepLdIqLsuPairs.valid (fst(s p)) l=true /\ address (fst(s p)) l=q /\ code (fst(s p)) l=4.
Proof.
 intros L Q M I W. pose proof (PipelineWriteMixed.decision _ _ _ _ _ L Q M) as D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (V:action (fst(s p)) q 17=4).
 { unfold action. rewrite (proj1 (wires _ _ Q I)). exact D. }
 destruct (winner d _ q H Q i 17%nat ltac:(lia) W V) as (l&T&U&C).
 unfold target in U. rewrite andb_true_iff,Z.eqb_eq in U.
 exists l. split;[lia|tauto].
Qed.
Theorem repeat_mixed init env s p q : DutTrace.legal init env s p -> 0<=q<64 ->
 mixed (fst(s p)) q -> repeated (fst(s p)) q.
Proof.
 intros L Q M. pose proof M as (i&b&[I _]&W&_).
 destruct (higher _ _ _ _ _ _ L Q M I W) as (l&T&U&E&_).
 exists i. split;[exact I|]. split;[exact W|].
 exists l. split;[lia|]. split;[lia|]. split;[exact U|].
 rewrite (location _ _ I),E. exact (eq_sym (proj1 (proj2 W))).
Qed.
End PipelineWriteWinner.
