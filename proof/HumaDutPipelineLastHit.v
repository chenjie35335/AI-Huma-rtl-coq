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
Module PipelineLastHit.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition LoadLogic ReadZero.
Lemma same init env s k i t m p j w l r :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 a<>0 -> allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 (S (S t)<=p<=j)%nat -> clears s p n -> GprLast.last s a k j ->
 recorded_tag (fst(s j)) n=a ->
 In (w,(l,r)) mapping -> ArbResults.hit (fst(s j)) a l r=true ->
 j=p /\ enabled (fst(s j)) w=true /\ rob_idx (fst(s j)) w=Z.of_nat n.
Proof.
 intros L E R n a Tag A Ord P C J Rec Map Hit.
 pose proof (proj1 J) as JK.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ K B)) as Cover.
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j K ltac:(lia))) as [d H].
   rewrite (WbRobPacket.route _ _ _ _ _ _ H Map) in Hit.
   apply andb_true_iff in Hit as [Sent Eq]. apply Z.eqb_eq in Eq.
   pose (h:=Z.to_nat (rob_idx (fst(s j)) w)).
   assert (Port:StqFastTypeQBHeldOnceSlot.port (fst(s j)) h w l r) by exact (conj Map (conj Sent eq_refl)).
   destruct (StqFastTypeQBHeldWaiting.result _ _ _ _ _ _ _ _ _ K Cover JK Port) as
      [(q&u&_&Emission&Dest&Run) [Window [Wait Pending]]].
   pose proof (StqFastTypeQBHeldAccount.bounded _ _ _ _ _ Port) as Bound.
   pose proof (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ (prefix _ _ _ _ j K ltac:(lia))
     Bound Emission Run) as Record.
   assert (Equal:h=n).
   { refine (CsrPathIqPairControl.unique init env s k n t m j K B
      (conj (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A) (proj2 A))
      Ord ltac:(lia) ltac:(rewrite Rec;exact Tag)
      h (conj Bound (conj Window Wait)) _).
     rewrite Record,Dest,Eq,Rec. reflexivity. }
   assert (Y:rob_idx (fst(s j)) w=Z.of_nat n).
   { rewrite <-Equal. unfold h. rewrite Z2Nat.id;[reflexivity|].
     exact (proj1 (bitSlice_bounds 101 108 (word (fst(s j)) (id (packet w))))). }
   rewrite Equal in Pending.
   assert (SameTime:j=p).
   { destruct (Nat.eq_dec j p);[assumption|].
     pose proof (preserve init env s (S p) k n K ltac:(lia) N
       (fun q B0=>proj2 (proj2 (proj1 A)) q ltac:(lia)) (proj2 C) j ltac:(lia)) as FalseBit.
     unfold WbRobEdge.ready in FalseBit. congruence. }
   unfold WbRobPacket.sent in Sent. repeat rewrite andb_true_iff in Sent.
   exact (conj SameTime (conj (proj2 (proj1 Sent)) Y)).
Qed.
End PipelineLastHit.
