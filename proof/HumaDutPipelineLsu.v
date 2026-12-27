From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutDecl HumaDutGuard.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutCapture HumaDutCapture0 HumaDutSlots HumaDutSlotsBank0 HumaDutPriority
 HumaDutEdge HumaDutEdgeRetire HumaDutMatchReplay HumaDutGprOrigin HumaDutGprOriginCommit
 HumaDutGprCommit HumaDutGprData HumaDutGprAddr HumaDutGprPositive HumaDutCsrEvent HumaDutCsrIrq
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontTranslation HumaDutFrontRetired HumaDutSharedIssue
 HumaDutPipelineWidth HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutNpcDeepRaw HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutExLoadReplay HumaDutChecker HumaDutCsrPathExact.
From coqutil.Z Require Import BitOps.
Import Frame Bus Capture.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobOwner HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobTransition
 HumaDutGprLast HumaDutWbRobPacket HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobCommit
 HumaDutPrf HumaDutArithmeticMask HumaDutRobDoneHistory HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldGap HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutArbResults HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutPipelineJoint HumaDutPipelineAge HumaDutPipelineInteger HumaDutGprOpIq
 HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout HumaDutGprLastPath HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprIqFire HumaDutWbRobOrdinary
 HumaDutNpcDeepLdIqReturn HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQPlain HumaDutPipelineCompletion
 HumaDutGprOriginMatch HumaDutWbRobEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutGprOpSource HumaDutGprOpIssue HumaDutGprOpIqPacket HumaDutGprIqGrant
 HumaDutGprIqHistory HumaDutStatusBits HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutWbRobLatest HumaDutWbRobGeneration HumaDutWbRobHistory HumaDutGprOrigin HumaDutExAlu
 HumaDutExAluEnable HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3 HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutPrfEdge HumaDutCsrPathRowHistory
 HumaDutStqWrite HumaDutBus HumaDutLdEnable HumaDutNpcDeepLifeWait HumaDutStqFastTypeQBHeldLong.
From Huma Require Import HumaDutNpcDeepLdIqAlu HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit HumaDutNpcDeepLdIqSerial HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldCover HumaDutStqFastTypeQBHeldSlow HumaDutPipelinePending HumaDutPipelineDispatch HumaDutArbExec HumaDutCsrNormalSlotMux.

From Huma Require Import HumaDutNpcDeepLdIqDrive HumaDutNpcDeepLdIqFeed HumaDutGprLastTrace HumaDutGprLastAlu
 HumaDutPipelineRecovery HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldOnceSlot HumaDutGprIqDispatch.


From Huma Require Import HumaDutCsrPathIqPairControl HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldDest.
From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldSeedMem
 HumaDutNpcDeepLdIqMemory HumaDutCsrPathPendingSource HumaDutExLoadFinal HumaDutExLoadPaths
 HumaDutArbIssue HumaDutArbVectors HumaDutWbRobExclusive HumaDutStateNextProducer.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
Module PipelineLsu.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition LoadLogic ReadZero.
Lemma origin init env s j a :
 DutTrace.legal init env s j -> a<>0 ->
 (forall h z,~StateNextProducer.mem_result (fst(s j)) h a z) ->
 GprLastPath.lsu (fst(s j)) a.
Proof.
 intros L A No l r M. destruct (ArbResults.hit _ _ _ _) eqn:E;[|reflexivity]. exfalso.
 assert (F:In l (firstn 4 ArbIssue.lanes)) by (apply (in_combine_l _ (firstn 4 ArbExec.routes) _ r);exact M).
 assert (I:In (l,r) WbRobExclusive.routes).
 { rewrite <- (firstn_skipn 4 WbRobExclusive.routes). apply in_app_iff. now left. }
 destruct (CsrPathPendingSource.paired _ _ _ _ ArbExec.routes_checked I) as [X _].
 assert (D:ArbIssue.match_tag (fst(s j)) a l=true).
 { unfold ArbIssue.match_tag,ArbVectors.tag,ArbVectors.fetch. rewrite X.
   unfold ArbResults.hit in E. destruct (flag (fst(s j)) PhysicalGuard.running);exact E. }
 destruct (CsrPathPendingSource.selected _ _ _ _ _ _ ExLoadPaths.attached
   (ExLoadFinal.on_trace _ _ _ _ L) F D) as (c&b&V&H).
 destruct (CsrPathPendingSource.mem _ _ _ _ A V H) as [h [z Z]]. exact (No _ _ Z).
Qed.
Theorem exclude init env s k i t m j :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 a<>0 -> allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 (S (S t)<=j<k)%nat -> recorded_tag (fst(s j)) n=a ->
 StqFastTypeQBHeldAccount.memory (fst(s j)) a -> GprLastPath.lsu (fst(s j)) a.
Proof.
 intros L E R n a Tag A Ord J Rec M.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 pose proof (prefix _ _ _ _ j K ltac:(lia)) as Lj.
 apply (origin _ _ _ _ _ Lj Tag). intros h z U.
 destruct (M h z U) as [[Act _] Eq].
 assert (Equal:h=n).
 { exact (CsrPathIqPairControl.unique init env s k n t m j K B
      (conj (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A) (proj2 A))
      Ord J ltac:(rewrite Rec;exact Tag) h Act (eq_trans Eq (eq_sym Rec))). }
 subst h. assert (A0:allocated_lane s j n t m).
 { destruct A as [[_ [Z Q]] Y]. split;[|exact Y]. split;[lia|].
   split;[exact Z|]. intros q H. apply Q;lia. }
 exact (NpcDeepLdIqMemory.excluded init env s j n t m (prefix _ _ _ _ (S j) K ltac:(lia))
   A0 (GprIqFire.fired _ _ _ _ _ _ _ K A Ord) (proj1 Act)
   (PipelineJoint.plain s k j B (Nat.lt_le_incl j k (proj2 J)))
   (proj1 (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A)) j ltac:(lia)))
   (StqFastTypeQBHeldSeedMem.trace _ _ _ _ _ _ _ Lj U)).
Qed.
Theorem resolve init env s k i t m j :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 a<>0 -> allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 (S (S t)<=j<k)%nat -> recorded_tag (fst(s j)) n=a ->
 GprLastPath.lsu (fst(s j)) a.
Proof.
 intros L E R n a Tag A Ord J Rec.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 exact (exclude _ _ _ _ _ _ _ _ L E R Tag A Ord J Rec
   (CsrPathIqLoadMatch.memory init env s k j a K (StqFastTypeQNoA.plain _ _ _ _ K R) (proj2 J) Tag)).
Qed.
End PipelineLsu.
