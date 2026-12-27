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
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
Module CsrPathIqHit.
Import CsrPathFreeOffer CsrPathFreeReq ResetOffers CsrPathFreeFire StqFastTypeQBFireRoute.
Lemma launch d st i r:observed d st -> (i<8)%nat -> SpecMap.hit st r i=true ->
 sent st i=true /\ GprPermitFlow.db st i=1 /\ StateNextInput.disabled st i=false /\ CsrPathOldLookup.rd st i=r.
Proof.
 intros H I X.
 assert (P:id (go i)=rob i /\ id (SpecMap.dest i)=id (CsrPathOldTree.addr i) /\ id (SpecMap.enable i)=id (ratlink i)).
 { clear -I. do 8 (destruct i;[repeat split;reflexivity|]);lia. }
 destruct P as (Eg&Eq&Ena).
 destruct (CsrPathFreeFire.wires _ I) as (A&B&C&D).
 destruct (network _ I) as (T&E&U&J&V&K).
 pose proof (launched H i I) as R0.
 rewrite Eg in R0.
 pose proof (tap_bit d st H _ _ _ T) as M0.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ B R0 M0) as R1.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ C R1 (tap_bit d st H _ _ _ (width_of _ _ _ U))) as R2.
 unfold SpecMap.hit in X. rewrite Ena,Eq,(ReadRoute.bit_value _ _ _ _ R2) in X.
 repeat rewrite andb_true_iff in X. destruct X as (((S&W)&N)&Q).
 split;[exact S|]. split.
 - change (StqWrite.cut (word st (GprPermitFlow.dec i)) 0 1=1).
   rewrite StqWrite.cut_zero,Z.mod_small by (try lia;exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ T))).
   exact (proj1 (Z.eqb_eq _ _) W).
 - split;[|apply Z.eqb_eq in Q;first [exact Q|symmetry;exact Q]].
   pose proof (tap_bit d st H _ _ _ (proj1 (StateNextInput.ports_ok _ I))) as G.
   assert (Y:PhysicalGuard.read d st (id (not_fp i)) (negb (StateNextInput.disabled st i))).
   { apply (compute _ _ H _ _ _ _ _ _ U).
     unfold ev,inv,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in G. rewrite G.
     unfold StateNextInput.disabled. destruct (flag st (id (StateNextFresh.fp (StateNextFresh.port i))));reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ Y) in N. now apply negb_true_iff in N.
Qed.
End CsrPathIqHit.
