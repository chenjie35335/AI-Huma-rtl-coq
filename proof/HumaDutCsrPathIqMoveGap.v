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
Module CsrPathIqMoveGap.
Import CsrPathIqMoveReal CsrPathRefGap CsrPathRefEdge CsrPathRefConserve StateNextPoolHistory WbRobRetained.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Variables (j:nat) (v:Z).
Hypothesis V:0<v<128.
Hypothesis J:(j<k)%nat.
Hypothesis S0:safe env s j.
Lemma stay u a b:(u<=j)%nat -> ExDivTrace.rst env u=true -> (b<=8)%nat ->
 refs (fst(s u)) v a=0 -> no_new (fst(s u)) v a b -> quiet (fst(s u)) v a b.
Proof.
 intros U R B. destruct u as [|u].
 - change (MatchDecodeBus.powered (env O)=true) in R. rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate.
 - pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as W.
   pose proof (CsrPathIqLimitReach.counted _ _ _ _ L N P (S u) ltac:(lia) R
     ltac:(intros x T;apply S0;lia)) as C.
   pose proof (CsrPathIqRatAlign.accurate_at _ _ _ _ (S u) L (or_intror (conj N P)) ltac:(lia) R) as A.
   exact (maintain _ _ _ _ W ltac:(intros t m B0;apply N;lia) ltac:(intros t B0;apply P;lia) R C A v a b V B).
Qed.
Theorem guarded_at q i a p:(i<=8)%nat -> 0<=a<128 -> (p<=j)%nat -> last env s a v p q ->
 (forall u,(q<u<=j)%nat -> ExDivTrace.rst env u=true) ->
 CsrPathIqMoveReal.unique env s q j i v a -> guarded env s q j i v a.
Proof.
 intros I A T (Q&B&K) R (U&Y&W).
 assert (Tail:write_back env s a v q -> forall h,StateNextPushEvent.action (fst(s q)) h a v ->
  quiet (fst(s q)) v (S h) 8).
 { intros D h E. refine (stay q (S h) 8 ltac:(lia) (proj1 D) ltac:(lia) _ (W D _ E)).
   destruct E as (H&M&_&F).
   pose proof (proj2 (proj1 (StateNextReusedTag.on_trace _ _ _ _ h (prefix _ _ _ _ q L ltac:(lia)) H) M)) as Z.
   cbv zeta in Z. rewrite F in Z. unfold refs. rewrite Z,Z.sub_diag;reflexivity. }
 split;[|exact Tail].
 assert (E:forall u,(q<u<=j)%nat -> refs (fst(s u)) v O=0).
 { induction u as [u IH] using lt_wf_ind. intro X.
   refine (CsrPathRefGap.zero _ _ _ q u O v (S q) a (prefix _ _ _ _ u L ltac:(lia))
    ltac:(lia) A ltac:(lia) ltac:(lia) _ ltac:(intros;apply R;lia) _).
   - split;[lia|]. split;[exact B|intros x H;lia].
   - split;[|exact Tail]. split;[|intros x H;lia].
     intros x H. exact (stay x O 8 ltac:(lia) (R x ltac:(lia)) ltac:(lia)
       (IH x ltac:(lia) ltac:(lia)) (U x ltac:(lia))). }
 split.
 - intros x H. exact (stay x O 8 ltac:(lia) (R x ltac:(lia)) ltac:(lia) (E x ltac:(lia)) (U x H)).
 - exact (stay j O i ltac:(lia) (R j ltac:(lia)) I (E j ltac:(lia)) Y).
Qed.
End Run.
End CsrPathIqMoveGap.
