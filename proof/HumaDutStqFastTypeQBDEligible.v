From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
Module StqFastTypeQBDEligible.
Import CsrPathFreeOffer CsrPathFreeReq ResetOffers CsrPathFreeFire CsrPathWawProducer.
Import StqFastTypeQBDSample.
Lemma ready init env s t i p r:
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 sampling env s (S t) i r p -> flag (fst(s p)) (id (lp (item i)))=true.
Proof.
 intros L [I A] W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) as D.
 clear H A d. induction t as [|t IH];destruct W as (T&P&R&X&Y&F);[lia|].
 pose proof (CsrPathFreeOffer.step _ _ _ _ _ L I D) as Z. cbv zeta in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R in Z. exact (proj2 Z).
 - rewrite (proj2 (Y (S t) ltac:(lia))) in Z.
   apply (IH G);[|exact Z]. split;[lia|]. refine (conj P (conj R (conj X (conj _ F)))).
   intros q J. apply Y;lia.
Qed.

Local Opaque NpcNextCache.cache ResetOffers.rows item.
Lemma firing d st i:observed d st -> (i<7)%nat -> MatchDecodeBus.take_rename st=true ->
 flag st (id (lp (item i)))=true -> flag st (id (StqFastTypeQBDByPins.producer i))=
 flag st (id (SpecMap.enable i)).
Proof.
 intros H Z R FL. change (flag st (id (CsrPathWawPins.producer i))=flag st (id (SpecMap.enable i))).
 assert (I:(i<8)%nat) by lia.
 destruct (CsrPathFreeFire.wires _ I) as (A&B&C&D).
 destruct (network _ I) as (T&E&U&J&V&K).
 destruct (row _ I) as [P [M _]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ M) as G.
 unfold ResetOffers.verify in G.
 do 4 (apply andb_true_iff in G as [G _]).
 apply andb_true_iff in G as [G E0]. apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [_ L0].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as OK.
 pose proof (wire_ok _ OK _ _ E0) as U0. rewrite P in U0.
 pose proof (index _ _ _ H I) as IX.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ (active st i) _ U0 IX
   (tap_bit d st H _ _ _ (NpcNextCache.width_ok _ OK _ _ L0))) as L1.
 pose proof (tap_bit d st H _ _ _ T) as M0.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ U)) as M1.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ V)) as M2.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ A L1 (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto))) as R0.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ B R0 M0) as R1.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ C R1 M1) as R2.
 destruct (valid _ Z) as (Y0&Y1&Y2).
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ Y0 M0 M1) as P0.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ Y1 IX P0) as P1.
 rewrite Y2,(ReadRoute.bit_value _ _ _ _ R2).

 rewrite (ReadRoute.bit_value _ _ _ _ P1).
 unfold MatchDecodeBus.take_rename in R. rewrite R,FL.
 now rewrite !andb_true_r, !andb_assoc.
Qed.
Theorem hit init env s a i r p j:
 DutTrace.legal init env s a -> RobEnqueue.active (fst(s a)) i ->
 sampling env s a i r p -> (j<i)%nat ->
 let st:=fst(s p) in StqFastTypeQBDByBranch.earlier st i j=SpecMap.hit st (StqFastTypeQBDLookup.rd st i) j.
Proof.
 intros L A W J st. pose proof (proj1 A) as I. pose proof (proj1 W) as B.
 destruct a;[lia|]. pose proof (ready _ _ _ _ _ _ _ L A W) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 unfold StqFastTypeQBDByBranch.earlier,SpecMap.hit.
 rewrite (firing _ st j H ltac:(lia) (proj1 (proj2 (proj2 W))) (CsrPathWawReady.earlier _ _ H _ _ I J P)).
 now rewrite Z.eqb_sym.
Qed.
End StqFastTypeQBDEligible.
