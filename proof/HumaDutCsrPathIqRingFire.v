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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathWawReady.

From Huma Require Import HumaDutCsrPathIqVersionWriter.

From Huma Require Import HumaDutStateNextReusedTag HumaDutWbRobNonzero HumaDutStateNextWindow.

From Huma Require Import HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeBits HumaDutCsrPathFreeReq
 HumaDutCsrPathFreeFire HumaDutRobDoneTally.
From Huma Require Import HumaDutCsrPathIqRingRank HumaDutCsrPathFreeOffer HumaDutStateNextReusedTag.
Module CsrPathIqRingFire.
Import CsrPathFreeOffer CsrPathFreeReq ResetOffers CsrPathFreeFire CsrPathIqRingRank RobTally StateNextWindow.
Local Opaque NpcNextCache.cache ResetOffers.rows item.
Lemma gate d st i:observed d st -> (i<8)%nat ->
 flag st (id (lp (item i)))=true -> MatchDecodeBus.take_rename st=true ->
 used st i=ask st i.
Proof.
 intros H I. destruct (CsrPathFreeFire.wires _ I) as (A&B&C&D).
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
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D R2 M2) as R3.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ E IX M0) as R4.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ J R4 M1) as R5.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ K R5 M2) as R6.

 intros F G0. pose proof (ReadRoute.bit_value _ _ _ _ R3) as Y.
 pose proof (ReadRoute.bit_value _ _ _ _ R6) as Z.
 change (flag st (id (link i))=flag st (CsrPathFreeBits.req i)).
 cbn [ReadZero.id] in Z. rewrite Y,Z. unfold MatchDecodeBus.take_rename in G0.
 rewrite G0,F,!andb_true_r. reflexivity.
Qed.
Definition pop st:=tally (used st) 8.
Theorem consumed init env s j i p a m0 :
 DutTrace.legal init env s j -> CsrPathIqOnceRank.claim env s j i p a ->
 CsrPathIqVersionWriter.writer env s j i p m0 ->
 (0<p<j)%nat /\ exists h,(h<8)%nat /\ address (fst(s p)) h=a /\ Z.of_nat h<pop (fst(s p)) /\ tally (used (fst(s p))) (S m0)=Z.of_nat h+1.
Proof.
 intros L (v&t&m&h&W&D&K&X&U&Y&_) (t0&r&W0&_). destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L W W0) as [_ <-]. pose proof (proj1 (proj1 W)) as T.
 pose proof (proj1 (proj2 W)) as Act. pose proof (proj1 Act) as M.
 pose proof (proj1 D) as B. split;[lia|]. exists h. split;[exact K|]. split;[exact Y|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 set (st:=fst(s p)) in *.
 destruct D as (G&P&Q&[V [Z _]]&F).
 pose proof (CsrPathWawReady.ready _ _ _ t m p (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))
   Act (conj G (conj P (conj Q (conj V (conj Z F)))))) as R.
 fold st in R. apply andb_prop in X as [X _].
 destruct (CsrPathIqRingRank.rank _ _ H _ _ M K X) as [D E].
 assert (A:tally (used st) (S m)=Z.of_nat h+1).
 { rewrite (equal _ (ask st) (S m) ltac:(intros l L0;refine (gate _ _ l H ltac:(lia) _ Q);
     destruct (Nat.eq_dec l m) as [->|];[exact R|exact (CsrPathWawReady.earlier _ _ H m l M ltac:(lia) R)])).
   cbn [tally]. now rewrite D,E. }
 pose proof (StateNextReusedTag.mono (used st) (S m) 8 M). unfold pop. split;[lia|exact A].
Qed.
End CsrPathIqRingFire.
