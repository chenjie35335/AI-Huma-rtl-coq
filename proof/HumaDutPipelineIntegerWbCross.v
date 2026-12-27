From Coq Require Import Logic.Decidable.
From Huma Require Import HumaDutArithmeticRoute.
From Huma Require Import HumaDutStqDataVersion.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineDualWitness
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWalkContract
 HumaDutPipelineZicsrWalk HumaDutWalkNextMode HumaDutCsrIrq HumaDutLdEnable
 HumaDutPipelineStable HumaDutPipelineRetirement.
From Huma Require Import HumaDutGprCommit HumaDutGprPositive HumaDutGprPositiveAddress
 HumaDutStqFastTypeRetire HumaDutResultRd HumaDutUValue HumaDutExLoadReplay
 HumaDutCapture HumaDutCapture0 HumaDutPc HumaDutSlotsBank0.
Import Capture PhysicalPc.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineRegular
 HumaDutPipelineTrapEvent HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineIntegerBundle HumaDutPipelineFiltered HumaDutPipelineAluConstant
 HumaDutPipelineAluReplay HumaDutPipelineAluEffect HumaDutExAlu HumaDutPrf HumaDutPipelineSymmetry
 HumaDutPipelineRegisterReference HumaDutPipelineIntegerBefore HumaDutPipelineDualWitness.
From Huma Require Import HumaDutPipelineExtraReplay HumaDutPipelineOperands
 HumaDutPipelineImmediateEval HumaDutPipelineImmediateOp HumaDutCompareExecution HumaDutShiftExecution
 HumaDutExCompare HumaDutCompareReg HumaDutShiftLookup HumaDutShiftRef HumaDutStatusBits HumaDutSeqCompare.
From Huma Require Import HumaDutArbReplay HumaDutLogicProducer HumaDutLogicExecution HumaDutCompareImm
 HumaDutNpcNextIndirect HumaDutPipelineImmediateTrace HumaDutMoveRoute HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualInteger HumaDutPipelineDirect.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutGprIqLayout
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqHistory HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutGprOrigin HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit
 HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutPipelineRecovery HumaDutGprIqDispatch.

From Huma Require Import HumaDutMoveRoute HumaDutPipelineImmediateDrive
 HumaDutPipelineImmediateTrace HumaDutPipelineImmediatePacket HumaDutPipelineImmediateLatch
 HumaDutPipelineImmediateSource HumaDutPipelineImmediateAlu HumaDutCsrPathIq
 HumaDutPipelineImmediateOrdinary.
From Huma Require Import HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutWbRobOrdinary HumaDutGprLastOp HumaDutStatusBits.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutWbRobTransition HumaDutPipelineFlexible HumaDutPipelineResult
 HumaDutUpperExecution HumaDutShiftProducer HumaDutAddProducer HumaDutStqDataVersion
 HumaDutPipelineDivide HumaDutExMulLookup HumaDutArithmeticRoute.
From Huma Require Import HumaDutRobDonePhysical HumaDutPipelineArithmetic HumaDutArithmetic.
From Huma Require Import HumaDutPipelineProductStall HumaDutPipelineProductReplay.
From Huma Require Import HumaDutWbRobExecution HumaDutStqFastTypeQBHeldOneIssue
 HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineDualDecide HumaDutPipelineWakeFind
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldSlow HumaDutWbRobEdge.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutPipelineIntegerConflict HumaDutPipelineDualRead HumaDutPipelineStoreBoth HumaDutPipelineIqRead HumaDutPipelineOperandGrant HumaDutPipelineRegisterReference.
From Huma Require Import HumaMul HumaDiv HumaDivControl HumaDutPipelineDivideDrive HumaDutExDiv.
From Huma Require Import HumaDutPipelineIntegerGrant HumaDutPipelineIntegerConstant HumaDutPipelineIntegerDelta
 HumaDutPipelineIntegerReplay HumaDutPipelineWakeEarly HumaDutNpcDeepLdIqVersion HumaDutPipelinePending
 HumaDutPipelineJoint HumaDutStqFastHistory HumaDutStqFastTypeQBHeldTime HumaDutCsrPathIqOperandMap
 HumaDutAddMove HumaDutStateNextLocal HumaDutRobDoneOrigin HumaDutStateNextProducer.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedExclusive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutEdge HumaDutArbProducer HumaDutArbIssue HumaDutArbResults
 HumaDutArbReplay HumaDutExLoadFinal HumaDutExLoadPaths HumaDutExLoadReplay
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutStqDataProducer HumaDutStqFastHistory
 HumaDutStqDataVersion HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqVersion HumaDutLoadCore
 HumaDutWbRobNonzero HumaDutPriority HumaDutRobDonePhysical HumaDutStqFastTypeQPlain
 HumaDutPipelineJoint HumaDutPipelinePending HumaDutWbRobCommit.
From Huma Require Import HumaDutNpcDeepLdIqAgSettled HumaDutNpcDeepLdIqFetch HumaDutStqFastGate.
From Huma Require Import HumaDutNpcDeepLdIqAluPast.
From Huma Require Import HumaDutNpcDeepLdIqLsuClaims HumaDutNpcDeepLdIqLsuGate HumaDutWbRobEdge HumaDutWbRobLoadFire HumaDutStqFastTypeQBWakeFuture HumaDutReadZero HumaDutExLoadResponse HumaDutExLoadPackets HumaDutBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutNpcDeepLdIqLsuCross.
From Huma Require Import HumaDutNpcDeepLdIqLsuSecond HumaDutNpcDeepLdIqLsuSticky
 HumaDutNpcDeepLdIqLsuSpan HumaDutNpcDeepLdFree HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIqLsuStable HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuStableData
 HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineIntegerWbOwner HumaDutPipelineIntegerWbData
 HumaDutPipelineLoadBits HumaDutPipelineLoadEqual HumaDutNpcDeepLdAg HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdWindow.
Module PipelineIntegerWbCross.
Import StqFastTypeQBHeldTime StqDataForward ArbReplay StqDataVersion LoadLogic PipelineIntegerReplay.
Definition changed s p k h n v :=
 PipelineIntegerReplay.changed s p k h n v /\
 PipelineDualDecide.conflict (fst(s p)) n /\
 exists u q,(k<=u<h)%nat /\ 0<=q<64 /\ PipelineIntegerWbData.conflict s p u n v q /\
 NpcDeepLdIqNetworks.read (fst(s k)) v=merged s p v /\
 ArbReplay.replay s v h=merged s u v /\ merged s p v<>merged s u v.
Lemma witness xs a:Z.lor a (fold_right Z.lor 0 xs)<>a -> exists b,In b xs /\ a<>b.
Proof.
 induction xs as [|x xs IH].
 - cbn [fold_right]. rewrite Z.lor_0_r. contradiction.
 - intros D. destruct (Z.eq_dec a x) as [<-|X].
   + cbn [fold_right] in D. rewrite Z.lor_assoc,Z.lor_diag in D.
     destruct (IH D) as [b [I B]]. exists b;auto with datatypes.
   + exists x;auto with datatypes.
Qed.
Lemma dual s p u n v q:
 (p<u)%nat -> 0<=q<64 -> PipelineIntegerWbData.conflict s p u n v q ->
 merged s p v<>merged s u v -> PipelineDualDecide.conflict (fst(s p)) n.
Proof.
 intros T Q (H&B&_&tail&List&Or&_) D. destruct (proj1 H p ltac:(lia)) as [P [I _]].
 exists q. refine (conj Q (conj _ (conj I (conj B _)))).
 - unfold NpcDeepLdAg.sent. unfold NpcDeepLdWindow.present in P. unfold NpcDeepLdKeep.state in B. rewrite P,B. reflexivity.
 - rewrite Or in D. destruct (witness _ _ D) as (b&Y&X).
   assert (A:In (merged s u v) (PipelineLoadBits.responses (fst(s p)) q)) by (rewrite List;now left).
   assert (C:In b (PipelineLoadBits.responses (fst(s p)) q)) by (rewrite List;now right).
   apply in_map_iff in A as (r&R&Pr). apply in_map_iff in C as (f&F&Pf).
   exists r,f. split;[exact Pr|]. split;[exact Pf|]. rewrite R,F. exact X.
Qed.
Lemma derive init env s limit p k h n v z:
 DutTrace.legal init env s limit -> StqFastTypeQPlain.no_atomic s limit ->
 PipelineIntegerWbOwner.retired env s limit p n -> (h<=limit)%nat ->
 covers env s h -> (0<p<k /\ k<h)%nat -> 0<v<128 ->
 ready env s p h -> StqFastHistory.active s p h -> quiet s (S p) h v ->
 mem_result (fst(s p)) n v z ->
 NpcDeepLdIqNetworks.read (fst(s k)) v<>replay s v h -> changed s p k h n v.
Proof.
 intros L N R0 Bound C T V R A Q M Diff.
 pose proof (prefix _ _ _ _ h L Bound) as H.
 pose proof (necessary _ _ _ _ _ _ _ _ _ H C T V R A Q M Diff) as Old.
 split;[exact Old|].
 destruct Old as (u&q&U&J&Un&Held&_&_&_&_&_&_&Mid&Rest&Read&Af&Ne).
 pose proof (NpcDeepLdIqLsuStable.bypass init env s h p k v n z H C T ltac:(lia) R Q (or_intror M)) as F.
 pose proof (prefix _ _ _ _ (S k) H ltac:(lia)) as K.
 assert (Eq:NpcDeepLdIqNetworks.read (fst(s k)) v=replay s v k).
 { unfold NpcDeepLdIqNetworks.read.
   rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ v K (proj1 (R k ltac:(lia))) ltac:(lia)),
     (StqDataProducer.history _ _ _ _ _ K V). unfold StqDataProducer.from_sources. now rewrite F. }
 rewrite Eq in Diff.
 destruct (last s k h v ltac:(lia) ltac:(intros t0 T0;apply A;lia) Diff) as (t&y&T0&Y&_&_).
 assert (Same:t=u).
 { destruct (Nat.lt_trichotomy t u) as [B|[B|B]];[rewrite (Mid t ltac:(lia)) in Y|exact B|rewrite (Rest t ltac:(lia)) in Y];contradiction. }
 subst t.
 destruct (StateNextProducer.origin _ _ _ _ v y (prefix _ _ _ _ u H ltac:(lia)) ltac:(lia) Y) as [m B].
 destruct (NpcDeepLdIqAgSettled.later init env s h p u v n z m y H C ltac:(lia) ltac:(lia)
   R Q (or_intror M) B) as [<- [_ [_ Load]]].
 pose proof (PipelineIntegerWbData.collision init env s limit p u n v z y q L N R0 ltac:(lia) ltac:(lia) Un M Load Ne J Held) as W.
 split;[exact (dual s p u n v q ltac:(lia) J W Ne)|].
 exists u,q. exact (conj U (conj J (conj W (conj Read (conj Af Ne))))).
Qed.
Import PipelineDualDecide PipelineWakeFind PipelineIntegerGrant.
Import Frame Bus WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero StqFastTypeQBHeldSelectAlu
 WbRobTransition PipelineImmediateEval PipelineImmediateTrace.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:=StqFastTypeQNoA.plain _ _ _ _ L N0.
Let I:=(proj1 (RobPhysical.event _ _ _ _ _ L E)).
Lemma later t m q b h d z:
 allocated_lane s j n t m -> (S t<q /\ S q<j)%nat ->
 let v:=PipelineRegisterReference.version old j i x b in 0<snd v<128 ->
 (h<q /\ z<18)%nat -> pulse s t (snd v) h d z ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)<>StqDataVersion.fetch s v ->
 changed s (stamp h z) q (fst v) d (snd v).
Proof.
 intros D [K J] v V [H Z] Pulse Diff.
 pose (r:=CsrPathIqOperandMap.src x b).
 assert (R:0<=r<32).
 { unfold r,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (A:v=(if r=?0 then (j,0) else StqDataVersion.version old j i r)) by (destruct b;reflexivity).
 destruct (Z.eqb_spec r 0);[rewrite A in V;cbn in V;lia|].
 assert (Power:DutTrace.signal (env (S h)) reset_n_id 1 1).
 { destruct (lt_dec h t) as [B|B].
   - destruct Pulse as (_&_&_&_&_&U).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S(S h)) L ltac:(lia))
       (proj1 (proj1 (U (S(S h)) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power init env s j i t m L E I N D (S h) ltac:(lia)). }
 destruct (PipelineWakeFind.selected init env s (S j) t _ h d z L N ltac:(lia) Power Z Pulse)
   as [Stamp [Hist [y M]]].
 pose proof (AddMove.bounded old j i r) as Bd. rewrite <-A in Bd.
 assert (Time:(q<fst v<=j)%nat) by lia.
 pose proof (prefix _ _ _ _ (fst v) L ltac:(lia)) as P.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ P (PipelineJoint.plain s (S j) (fst v) N ltac:(lia)))) as Cov.
 pose proof (NpcDeepLdIqVersion.generation init env s j i t m L E I N D) as Gen.
 assert (Ready:StqFastTypeQBHeldTime.ready env s (S t) (fst v)).
 { intros a Q. destruct (proj1 (proj2 (proj1 Gen)) a ltac:(lia)) as [U [F _]]. exact (conj U F). }
 pose proof (NpcDeepLdIqVersion.quiet init env s j i t m L E I N D (S(S t)) r ltac:(lia) ltac:(lia)) as Quiet.
 fold old in Quiet. rewrite <-A in Quiet.
 destruct (PipelineWakeEarly.extend init env s (fst v) (stamp h z) t (snd v) d P (proj1 Cov)
   ltac:(lia) Hist Ready Quiet) as [Y U].
 assert (Act:StqFastHistory.active s (stamp h z) (fst v)).
 { intros a W. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ a P ltac:(lia))).
   destruct (le_dec a t);[exact (proj1 (Y a ltac:(lia)))|].
   exact (NpcDeepLdIqVersion.power init env s j i t m L E I N D a ltac:(lia)). }
 unfold StqDataVersion.fetch in Diff. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)) in Diff.
 assert (Owner:PipelineIntegerWbOwner.retired env s (S j) (stamp h z) d).
 { apply (PipelineIntegerWbOwner.owner init env s j i t m (stamp h z) d r y q L E I N D ltac:(lia) ltac:(lia)).
   all:fold old; rewrite <-A; first [lia|exact M|exact Hist]. }
 exact (derive init env s (S j) (stamp h z) q (fst v) d (snd v) y L N Owner ltac:(lia) Cov ltac:(lia) V Y Act U M Diff).
Qed.
End Report.
End PipelineIntegerWbCross.
