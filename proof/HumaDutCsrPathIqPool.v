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
From Huma Require Import HumaDutCsrPathIqMoveIdle HumaDutCsrPathRefGap HumaDutCsrPathRefBudget
 HumaDutCsrPathRefEdge HumaDutCsrPathMarkerOrigin HumaDutStateNextPoolHistory
 HumaDutStateNextCounterPort HumaDutStateNextWindow HumaDutExDivTrace.
Module CsrPathIqPool.
Import WbRobRetained StateNextPoolHistory StateNextWindow.
Definition separated env s j n :=
 let v:=recorded_tag (fst(s j)) n in
 forall t m p h u, WbRobNonzero.allocated_lane s j n t m ->
 StateNextSource.selected env s m t p -> StateNextInput.elim (fst(s p)) m=false ->
 StateNextFree.grant (fst(s p)) m v h ->
 let a:=address (fst(s p)) h in last env s a v p u ->
 CsrPathRefGap.guarded env s u j O v a.
Lemma empty init env s j n :
 DutTrace.legal init env s j -> (0<j)%nat ->
 StateNextLocal.reserved (fst(s j)) n -> separated env s j n ->
 let v:=recorded_tag (fst(s j)) n in 0<=v<128 /\ StateNextCounterPort.count (fst(s j)) v=0.
Proof.
 intros L J R G v.
 destruct (CsrPathIqMoveIdle.original _ _ _ _ _ L J R) as (t&m&p&h&D&P&E&B).
 pose proof (proj1 (proj1 D)) as T. pose proof (proj1 P) as Pos.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as LP.
 set (a:=address (fst(s p)) h) in *.
 assert (Addr:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (Data:StateNextArray.data (fst(s p)) a=v) by exact (eq_sym (proj2 (proj2 (proj2 (proj2 B))))).
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ LP (proj1 Pos) Addr Data) as (u&Q).
 pose proof (G _ _ _ _ _ D P E B Q) as Guard.
 assert (V:0<=v<128).
 { destruct (Frame.at_edge _ _ _ _ LP) as [e H]. rewrite <-Data.
   exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ Addr)))). }
 split;[exact V|].
 destruct R as [[N _] NZ]. destruct D as [[_ [A U]] _].
 assert (Run:forall k,(u<k<j)%nat -> ExDivTrace.rst env k=true).
 { intros k K. destruct (Nat.lt_trichotomy k p) as [C|[->|C]].
   - exact (proj1 (proj2 (proj2 Q) k ltac:(lia))).
   - exact (proj1 (proj2 P)).
   - destruct (Nat.le_gt_cases k t) as [M|M].
     + exact (proj1 (proj2 (proj2 (proj2 (proj2 P))) k ltac:(lia))).
     + apply (CsrPathMarkerOrigin.powered _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))).
       destruct (Nat.eq_dec k (S t)) as [->|X].
       * exact (proj1 (WbRobOwner.preserved _ _ _ _ _ _ L N T A U NZ)).
       * exact (proj2 (WbRobHistory.tags _ _ _ _ _ _ L T N U NZ) k ltac:(lia)). }
 rewrite <-CsrPathRefBudget.at_start.
 exact (CsrPathRefGap.zero _ _ _ u _ O v p a L ltac:(lia) Addr V NZ Q Run Guard).
Qed.
End CsrPathIqPool.
