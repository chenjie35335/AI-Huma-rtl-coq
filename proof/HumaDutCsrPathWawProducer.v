From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutStateNextGrant.
From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutResetRename HumaDutNpcNextCache.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathOldLaunch HumaDutCsrPathWawMerge HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap HumaDutSpecTimeline.
Module CsrPathWawProducer.
Import CsrPathFreeOffer CsrPathFreeReq ResetOffers CsrPathFreeFire.
Definition gate i:=nth i [L 169265 17 307;L 169281 17 415;L 169295 18 105;L 169311 19 6;L 169325 19 114;L 169342 20 21;L 169359 20 129] StateNextGrant.none.
Lemma valid i:(i<7)%nat ->
 drives (gate i) 1 (band (node (GprPermitFlow.dec i)) (op (not_fp i))) /\
 drives (CsrPathWawPins.producer i) 1 (band (ResetRename.sel 256533 (Z.of_nat i)) (op (gate i))) /\
 id (SpecMap.enable i)=id (ratlink i).
Proof. intro I. do 7 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Local Opaque NpcNextCache.cache ResetOffers.rows item.
Lemma firing d st i:observed d st -> (i<7)%nat -> MatchDecodeBus.take_rename st=true ->
 flag st (id (lp (item i)))=true -> flag st (id (CsrPathWawPins.producer i))=true ->
 flag st (id (SpecMap.enable i))=true.
Proof.
 intros H Z R FL PR. assert (I:(i<8)%nat) by lia.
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
 rewrite (ReadRoute.bit_value _ _ _ _ P1) in PR.
 unfold MatchDecodeBus.take_rename in R. rewrite R,FL.
 rewrite !andb_true_iff in PR. destruct PR as (X0&X1&X2). now rewrite X0,X1,X2.
Qed.
Theorem selected init env s t i p:
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p ->
 let st:=fst(s p) in CsrPathOldLaunch.hit st i=true ->
 exists j,(j<i)%nat /\ flag st (id (SpecMap.enable j))=true /\
 CsrPathOldLaunch.bypass st i=SpecTimeline.allocation st j.
Proof.
 intros L A W st X. pose proof (proj1 A) as I. pose proof (proj1 W) as P.
 pose proof (CsrPathWawReady.ready _ _ _ _ _ _ L A W) as F.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H]. fold st in H.
 destruct (CsrPathWawMerge.source _ _ _ H I X) as (j&J&U&B).
 exists j. refine (conj J (conj _ B)).
 exact (firing d st j H ltac:(lia) (proj1 (proj2 (proj2 W))) (CsrPathWawReady.earlier _ _ H _ _ I J F) U).
Qed.
End CsrPathWawProducer.
