From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource
 HumaDutStateNextGrant HumaDutStateNextOnehot HumaDutStateNextMuxTree HumaDutStateNextMux
 HumaDutStateNextPending.
From Huma Require Import HumaDutStateNextClaim.
From Huma Require Import HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth
 HumaDutStateNextConflict.
From Huma Require Import HumaDutCsrPathIqMoveType HumaDutCsrPathIqMoveMask HumaDutStateNextFree.
Module CsrPathIqMoveIdle.
Import WbRobRetained StateNextInput WbRobNonzero.
Lemma idle init env s k n t m p :
 DutTrace.legal init env s k -> (n<128)%nat -> allocated_lane s k n t m ->
 recorded_tag (fst(s k)) n<>0 -> StateNextSource.selected env s m t p ->
 elim (fst(s p)) m=true -> StqWrite.cut (WbRobOrdinary.packet s t m) 132 1=1 ->
 RobIndex.phy_pending (fst(s k)) n=0.
Proof.
 intros L N D Z P A B.
 pose proof (WbRobExecution.seeded _ _ _ _ _ _ _ L N D Z) as Seed.
 destruct D as [[T [_ U]] [[M _] _]].
 apply (StateNextPending.stable _ _ _ (S(S t)) _ _ L N T U).
 rewrite Seed.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 assert (I:In (WbRobEnqueue.lane m) MatchDispatch.dispatch) by (apply nth_In;exact M).
 apply (CsrPathIqMoveMask.empty _ _ _ H I).
 all: destruct (proj1 (Forall_forall _ _) WbRobOrdinary.latches _ I) as [X Y];
     destruct (DutEdge.at_edge _ _ _ _ K) as [e [G V]].
 - rewrite (Capture.capture _ _ _ G V _ _ _ X).
   exact (CsrPathIqMoveType.kind _ _ _ _ _ _ (DutEdge.previous _ _ _ _ K) M P A).
 - rewrite (Capture.capture _ _ _ G V _ _ _ Y). exact B.
Qed.
Theorem original init env s k n :
 DutTrace.legal init env s k -> (0<k)%nat -> StateNextLocal.reserved (fst(s k)) n ->
 let a:=recorded_tag (fst(s k)) n in
 exists t m p h, allocated_lane s k n t m /\ StateNextSource.selected env s m t p /\
   elim (fst(s p)) m=false /\ StateNextFree.grant (fst(s p)) m a h.
Proof.
 intros L K [[N [_ Pending]] Z] a.
 destruct (StateNextOwner.recorded _ _ _ _ _ a L K N eq_refl Z) as (t&u&[[T [R Q]] C]&M&E&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d X].
 destruct (proj1 (WbRobEnqueue.allocation d _ n u X N) (conj R C)) as [i [U ->]].
 pose proof (proj1 (proj1 U)) as I.
 change (WbRobOwned.rename s t i=a) in E.
 destruct (StateNextSource.source _ _ _ _ i (prefix _ _ _ _ t L ltac:(lia)) I
    ltac:(rewrite E;exact Z)) as [p [S0 P]].
 assert (Lane:allocated_lane s k n t i) by exact (conj (conj T (conj R Q)) U).
 change (fst (packet (fst (s t)) i)=a) in E.
 assert (B:StqWrite.cut (WbRobOrdinary.packet s t i) 132 1=Z.b2z (elim (fst(s p)) i))
   by exact (f_equal snd P).
 rewrite P in E.
 destruct (elim (fst (s p)) i) eqn:F.
 - exfalso. exact (Pending (idle _ _ _ _ _ _ _ _ L N Lane Z S0 F B)).
 - change (alloc (fst(s p)) i=a) in E.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(pose proof (proj1 S0);lia))) as [e Y].
   pose proof (StateNextMux.allocated _ _ Y i I) as D.
   unfold StateNextMux.candidate_value in D. rewrite E in D.
   destruct D as [D|(h&Bh&V&A&G)];[exfalso;exact (Z D)|].
   exists t,i,p,h. refine (conj Lane (conj S0 (conj F _))).
   exact (conj Bh (conj (StateNextDepth.in_range _ _ Y _ Bh A) (conj V (conj A
       (eq_trans G (StateNextWindow.selected _ _ Y _ Bh)))))).
Qed.
End CsrPathIqMoveIdle.
