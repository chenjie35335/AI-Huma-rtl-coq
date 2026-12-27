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
From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutCsrPathIqRatWriter
 HumaDutCsrPathIqPrepaid HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqSampled HumaDutCsrPathIqDependency
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutNpcDeepTagUnited HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutCsrPathIqVersion HumaDutCsrPathIqAmoTrace
 HumaDutCsrPathOldRelease HumaDutCsrPathIqByVersion HumaDutCsrPathOldMove HumaDutMoveShape HumaDutMoveFlow
 HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqLimitOrigin HumaDutCsrPathExtraRat HumaDutCsrPathFreeClaim
 HumaDutCsrPathRefEdge HumaDutCsrPathIqRatExact HumaDutCsrPathRefBound HumaDutCsrPathRefReach HumaDutCsrPathRefSeed
 HumaDutCsrPathRefConserve HumaDutCsrPathSnapRepair HumaDutCsrPathExtraTag HumaDutCsrPathIqLimitDelta HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathIqMoveDisjoint HumaDutCsrPathIqLimitProtect HumaDutCsrPathIqLimitReach
 HumaDutCsrPathIqByBranch HumaDutCsrPathRefGap HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutCsrPathIqMoveReal HumaDutStateNextReusedTag HumaDutGprPermit
 HumaDutCsrPathRefBudget HumaDutCsrPathMarkerOrigin HumaDutWbRobHistory HumaDutWbRobOwner
 HumaDutRobDonePort HumaDutRobDoneCursor HumaDutWbRobNonzero HumaDutStateNextWindow.
From Huma Require Import HumaDutCsrPathIqMoveGap HumaDutRobDonePhysical HumaDutStateNextSource HumaDutStateNextFree
 HumaDutStateNextLocal HumaDutStateNextArray HumaDutCsrPathIqPool HumaDutCsrPathFreeOrigin HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathIqMoveOnly HumaDutStateNextPushIndex HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqOnceGate HumaDutStateNextExclusive HumaDutRobDoneHistory.
Module CsrPathIqOnceRank.
Import CsrPathIqOnceGate CsrPathIqOrdered CsrPathIqVersionWriter CsrPathFreeClaim
 CsrPathMarkerOrigin WbRobRetained StateNextWindow StateNextPoolHistory StqFastTypeQBOrder.
Definition claim env s j i p a:=exists v,provenance env s j i v p a.
Definition recycle env s k :=
 forall j i u h p t a,(0<u<=j /\ j<k /\ h<8 /\ i<8 /\ p<t)%nat ->
 before u h j i -> ExDivTrace.rst env u=true -> ExDivTrace.rst env j=true ->
 alloc (fst(s u)) h=true -> alloc (fst(s j)) i=true ->
 claim env s u h p a -> claim env s j i t a ->
 ~kept env s a (Nat.pred p) t.
Lemma granted init env s j i p a :
 DutTrace.legal init env s j -> (0<j)%nat -> (i<8)%nat -> alloc (fst(s j)) i=true ->
 claim env s j i p a -> retired s j i /\ (0<p<j)%nat /\
 exists m h,(m<8)%nat /\ (h<8)%nat /\ writer env s j i p m /\ CsrPathFreeTag.pick (fst(s p)) m h=true /\
 address (fst(s p)) h=a.
Proof.
 destruct j as [|j];[lia|]. intros L J I E (v&t&m&h&W&D&K&X&U&Y&_).
 pose proof (proj1 (proj1 (andb_true_iff _ _) E)) as En.
 pose proof (proj1 (proj1 W)) as Time. pose proof (proj1 D) as B.
 split;[exact (CsrPathIqSampled.position _ _ _ _ _ L I En)|]. split;[lia|].
 exists m,h. split;[exact (proj1 (proj1 (proj2 W)))|]. split;[exact K|]. split;[|auto].
 destruct (CsrPathIqRatWriter.evidence _ _ _ _ _ L I En) as (_&t0&m0&p0&[A [_ R]]&_).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L W A) as [Eq _]. subst t0.
 assert (F:CsrPathOldRelease.launched env s (S j) i t m p).
 { split;[exact W|split;[|exact R]]. destruct D as (G&P&Q&[V [T _]]&Z). exact (conj G (conj P (conj Q (conj V (conj T Z))))). }
 exact (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ L F)).
Qed.
Lemma earlier init env s j i u h p t a :
 DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 (0<u<=j)%nat -> (h<8)%nat -> (i<8)%nat -> before u h j i ->
 alloc (fst(s u)) h=true -> alloc (fst(s j)) i=true ->
 claim env s u h p a -> claim env s j i t a -> (p<t)%nat.
Proof.
 intros L R U H I E X Y D G.
 destruct (granted _ _ _ _ _ _ _ (prefix _ _ _ _ u L (proj2 U)) (proj1 U) H X D)
   as (A&B&m&b&M&K&W&Q&F).
 destruct (granted _ _ _ j _ _ _ L ltac:(lia) I Y G) as (A0&B0&m0&b0&M0&K0&W0&Q0&F0).
 destruct (CsrPathIqOrdered.earlier _ _ _ _ _ _ _ _ _ _ _ L R E A A0 W W0) as [V|[V Z]];[exact V|].
 subst t. exfalso. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d O].
 assert (b=b0).
 { unfold address in F,F0.
   pose proof (Z.div_mod (head (fst(s p))+Z.of_nat b) 128 ltac:(lia)).
   pose proof (Z.div_mod (head (fst(s p))+Z.of_nat b0) 128 ltac:(lia)). lia. }
 subst b0. apply andb_prop in Q as [Q _]. apply andb_prop in Q0 as [Q0 _].
 pose proof (StateNextExclusive.same_rank _ _ O _ _ _ K M M0 Q Q0). lia.
Qed.
Theorem retired_once init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 recycle env s k -> CsrPathIqOncePool.retired env s k.
Proof.
 intros L N P G j J R i I E a q (t&D&W) u h U H O S0 A (p&B&X).
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as V.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ V ltac:(intros x b T;apply N;lia)
    ltac:(intros x T;apply P;lia))) as M.
 assert (J0:(0<u<=j)%nat) by (unfold before in O;lia).
 assert (B1:claim env s u h p a) by (eexists;exact B).
 assert (D1:claim env s j i t a) by (eexists;exact D).
 pose proof (earlier _ _ _ _ _ _ _ p t a V M J0 H I O A E B1 D1) as Q.
 apply (G j i u h p t a ltac:(lia) O S0 R A E B1 D1).
 intros x Y. apply (proj2 (proj2 W)). pose proof (proj1 X). lia.
Qed.
End CsrPathIqOnceRank.
