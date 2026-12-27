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
Module CsrPathIqLimitProtect.
Import CsrPathIqRatCount CsrPathIqRatFlow CsrPathIqLimitOrigin CsrPathRefEdge.
Definition protected s k i:=forall r,0<r<33 -> (read s k i r=32 <-> r=32).
Definition exact_at s k:=forall i,(i<=8)%nat -> forall v,0<v<128 ->
 refs (fst(s k)) v i=tally (read s k i) v 32.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis N:StqFastTypeQPlain.no_atomic s (S k).
Hypothesis P:StqFastTypeQBUnited.pending env s (S k).
Hypothesis R:ExDivTrace.rst env (S k)=true.
Let st:=fst(s(S k)).
Hypothesis H:forall j,(0<j<S k)%nat -> ExDivTrace.rst env j=true ->
 forall h,(h<=8)%nat -> protected s j h.
Hypothesis F:forall i,(i<8)%nat -> CsrPathFreeClaim.alloc st i=true -> refs st (Prf.preg st i) i=0.
Hypothesis C:exact_at s (S k).
Lemma snapshot_ok:protected s (S k) O.
Proof.
 intros r B. change (snapshot s (S k) r=32 <-> r=32).
 destruct k as [|j].
 - rewrite (reset_map _ _ _ _ (DutEdge.previous _ _ _ _ L) B). tauto.
 - rewrite (CsrPathIqRatFlow.current _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B).
   destruct (ExDivTrace.rst env (S j)) eqn:J;[exact (H (S j) ltac:(lia) J 8%nat ltac:(lia) _ B)|tauto].
Qed.
Lemma target i:(i<8)%nat -> Reclaim.enabled st i=true -> Dest.dest st i<>32.
Proof.
 intros I E. destruct (CsrPathIqRatWriter.evidence _ _ _ _ _ L I E) as (_&t&m&p&W&D&_).
 unfold st. rewrite D. exact (CsrPathIqAmoTrace.ordinary _ _ _ _ _ _ _ _ L N W).
Qed.
Lemma owner i:(i<8)%nat -> Reclaim.enabled st i=true ->
 (forall h,(h<=i)%nat -> protected s (S k) h) -> Prf.preg st i<>32.
Proof.
 intros I E U. destruct (RobFlags.on st i 87) eqn:Y.
 - destruct (CsrPathLimitArrival.retired _ _ _ _ _ L I E Y) as (t&m&p&D&A&Z&_).
   pose proof (proj1 (CsrPathIqSampled.sampled _ _ _ _ _ _ _ _ L D)) as W.
   pose proof (CsrPathIqSampled.position _ _ _ _ _ L I E) as T.
   pose proof (proj1 (proj1 (proj2 (proj1 D)))) as M.
   pose proof (proj1 (proj1 (proj1 D))) as Time.
   pose proof (proj1 (proj1 (proj2 D))) as B.
   destruct p as [|p];[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as V.
   pose proof (CsrPathOldMove.decoded _ _ _ _ _ V M) as G.
   destruct (Frame.at_edge _ _ _ _ V) as [d O].
   pose proof (proj1 (MoveShape.forced _ _ O _ M A)) as Nz.
   set (r:=MoveFlow.db (fst(s(S p))) m) in *.
   destruct (CsrPathIqLimitOrigin.origin _ _ _ _ L N P R _ _ _ r T W I ltac:(lia))
     as (j&h&J&Q&X&Y0&Z0).
   assert (S0:protected s j h).
   { destruct (Nat.eq_dec j (S k)) as [->|];[apply U;auto|apply H;auto;lia]. }
   unfold st. rewrite Z,(proj2 (CsrPathIqByVersion.lookup _ _ _ _ _ V M)). fold r. rewrite <-Z0.
   intro A0. pose proof (proj1 (S0 r ltac:(lia)) A0). lia.
 - intro B. assert (A:CsrPathFreeClaim.alloc st i=true) by (unfold CsrPathFreeClaim.alloc;rewrite E,Y;reflexivity).
   pose proof (F _ I A) as Z. rewrite B in Z. change (refs (fst(s(S k))) 32 i=0) in Z. pose proof (eq_trans (eq_sym (C i ltac:(lia) 32 ltac:(lia))) Z) as Val.
   pose proof (proj2 (U i ltac:(lia) 32 ltac:(lia)) eq_refl) as Q.
   pose proof (proj2 (positive (read s (S k) i) 32 32) 32 ltac:(lia) Q). lia.
Qed.
Theorem all_slots i:(i<=8)%nat -> protected s (S k) i.
Proof.
 induction i as [i IH] using lt_wf_ind. intro I. destruct i as [|i];[exact snapshot_ok|].
 intros r B. rewrite step. unfold CsrPathExtraRat.hit. fold st.
 destruct (Reclaim.enabled st i) eqn:E;[|apply IH;lia].
 destruct (Z.eqb_spec (Dest.dest st i) r) as [<-|];[|apply IH;lia].
 pose proof (target i I E). pose proof (owner i I E ltac:(intros h J;apply IH;lia)). tauto.
Qed.
End Run.
End CsrPathIqLimitProtect.
