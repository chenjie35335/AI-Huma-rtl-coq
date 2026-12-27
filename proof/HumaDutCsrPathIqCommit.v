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
Module CsrPathIqCommit.
Import CsrPathFreeOffer CsrPathFreeReq ResetOffers CsrPathFreeFire CsrPathWawProducer.
Lemma ready init env s t i p:
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p -> active (fst(s p)) i=true /\ flag (fst(s p)) (id (lp (item i)))=true.
Proof.
 intros L [I A] W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) as D.
 clear H A d. induction t as [|t IH];destruct W as (T&P&R&X&F&Y);[lia|].
 pose proof (CsrPathFreeOffer.step _ _ _ _ _ L I D) as Z. cbv zeta in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R in Z. exact Z.
 - rewrite (proj2 (Y (S t) ltac:(lia))) in Z.
   apply (IH G);[|exact Z]. split;[lia|]. refine (conj P (conj R (conj X (conj F _)))).
   intros q J. apply Y;lia.
Qed.

Local Opaque NpcNextCache.cache ResetOffers.rows item.
Local Lemma metadata i : (i<8)%nat ->
 id (SpecMap.dest i)=id (CsrPathOldTree.addr i) /\
 id (SpecMap.enable i)=id (ratlink i).
Proof. intro I. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Lemma firing d st i:observed d st -> (i<8)%nat -> MatchDecodeBus.take_rename st=true ->
 active st i=true -> flag st (id (lp (item i)))=true ->
 GprPermitFlow.db st i=1 -> StateNextInput.disabled st i=false ->
 SpecMap.hit st (CsrPathOldLookup.rd st i) i=true.
Proof.
 intros H I R Active FL Perm Fp.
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
 assert (W:flag st (GprPermitFlow.dec i)=true).
 { change (StqWrite.cut (word st (GprPermitFlow.dec i)) 0 1=1) in Perm.
   rewrite StqWrite.cut_zero,Z.mod_small in Perm by (try lia;exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ T))).
   exact (proj2 (Z.eqb_eq _ _) Perm). }
 assert (Not:flag st (id (not_fp i))=true)
  by exact (ReadRoute.bit_value _ _ _ _ (invert _ _ _ _ H U (proj1 (StateNextInput.ports_ok _ I)) Fp)).
 destruct (metadata i I) as [Eq Ena].
 unfold SpecMap.hit,CsrPathOldLookup.rd. rewrite Ena,Eq,Z.eqb_refl,(ReadRoute.bit_value _ _ _ _ R2).
 unfold MatchDecodeBus.take_rename in R. rewrite R,FL,Active,W,Not. reflexivity.
Qed.
Theorem assigned init env s t i p :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 CsrPathOldLaunch.window env s t i p ->
 SpecMap.hit (fst(s p)) (CsrPathOldLookup.rd (fst(s p)) i) i=true.
Proof.
 intros L A W. destruct (ready _ _ _ _ _ _ L A W) as [X Y].
 destruct W as (J&_&R&E&F&_).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 exact (firing _ _ _ H (proj1 A) R X Y E F).
Qed.
End CsrPathIqCommit.
