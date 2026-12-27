From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign HumaDutUpperExecution HumaDutAddImmediate HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutPrf HumaDutWbRobCommit HumaDutArbResults
 HumaDutRs1Rows HumaDutRs1Decode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute
 HumaDutRead HumaDutReadLanes HumaDutStqDataVersion HumaDutStqDataFold HumaDutReadZero
 HumaDutNpcNextField HumaDutStatusBits.
From Huma Require Import HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus
 HumaDutWbRobFinal HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDonePhysical.
From Huma Require Import HumaDutMoveFlow HumaDutMoveSample HumaDutMoveTree HumaDutStqFastTypeFault
 HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutMatchLatch HumaDutMatchExtract HumaDutStqWrite
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary
 HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutRobDonePort HumaDutWbRobSource.
From Huma Require Import HumaDutStateNextFresh HumaDutGprPermitFlow HumaDutGprPositiveFlow HumaDutCsrPathFreeValid HumaDutCsrPathFreeZero HumaDutOriginTag HumaDutGprOriginCert HumaDutWb.
From Huma Require Import HumaDutCsrPathFreeOrigin HumaDutCsrPathFreeReq HumaDutCsrPathAllocation HumaDutCsrPathCommit HumaDutPrf HumaDutRobDoneEnqueue HumaDutRobFlags HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathOldReplay HumaDutCsrPathOldLaunch HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutRobDoneCursor HumaDutCsrPathFreeRetire HumaDutCsrPathExtraTag HumaDutCsrPathOldMove HumaDutCsrPathOldMaintain
 HumaDutCsrPathOldInduct HumaDutCsrPathWawInduct HumaDutSpecTimeline HumaDutReclaim HumaDutRobMask HumaDutWbRobEnqueue HumaDutWbRobOrigin HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathMarkerReplay HumaDutCsrPathFreeClaim HumaDutCsrPathFreeTag
 HumaDutStateNextWindow HumaDutStateNextArray HumaDutStateNextPoolHistory HumaDutStateNextDepth HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathOldRelease HumaDutCsrPathOldReplay HumaDutCsrPathOldLookup
 HumaDutCsrPathOldCert HumaDutCsrPathOldEdge HumaDutCsrPathOldLaunch HumaDutCsrPathOldTree HumaDutSqNextFields
 HumaDutGprPositiveFlow HumaDutGprOrigin HumaDutGprOriginCert HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqRatWriter HumaDutCsrPathIqHit HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBFireRoute HumaDutSpecMap HumaDutPc HumaDutWbRobGeneration HumaDutWbRobCommit HumaDutSpecCommit.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqIntent
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBPaidResident HumaDutRobDoneSpan HumaDutRobMask.
Module CsrPathIqPaid.
Import GprOriginCert WbRobRetained CsrPathIqOrdered CsrPathIqIntent.
Lemma replay init env s j n t b:
 DutTrace.legal init env s j -> (n<128)%nat -> WbRobNonzero.allocated_lane s j n t b ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprOrigin.replay s j n=WbRobOrdinary.packet s t b.
Proof.
 intros L N [[T [A U]] I] R. unfold unallocated in U.
 induction j as [|j IH];[lia|].
 destruct (Nat.eq_dec j (S t)) as [->|E].
 - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [B C].
   cbn [GprOrigin.replay]. rewrite (R (S t) ltac:(lia)),B. unfold GprOrigin.packet_at. rewrite C. reflexivity.
 - specialize (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply U;lia) ltac:(intros;apply R;lia)).
   specialize (R j ltac:(lia)). specialize (U j ltac:(lia)).
   destruct j;[lia|]. cbn [GprOrigin.replay]. rewrite R,U. exact IH.
Qed.
Lemma hit init env s j h r :
 DutTrace.legal init env s (S j) -> (h<8)%nat -> 0<r<32 -> EdgeRetire.rob_valid (fst(s(S j))) h=1 ->
 CsrIrq.taken (fst(s(S j)))=false -> RobFlags.exceptions (fst(s(S j))) h=false ->
 request (GprOrigin.source s (S j) h) r -> StateNextCondition.hit (fst(s(S j))) r h=true.
Proof.
 intros L I B E Irq F (V&D&A).
 rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I) in V.
 rewrite <- (GprOrigin.read _ _ _ _ _ Suppress L I) in D.
 rewrite <- (GprOrigin.read _ _ _ _ _ Address L I) in A.
 change (Dest.dest (fst(s(S j))) h=r) in A.
 assert (P:RobFlags.on (fst(s(S j))) h 85=true) by exact (proj2 (Z.eqb_eq _ _) V).
 assert (S0:RobFlags.on (fst(s(S j))) h 86=false) by exact (proj2 (Z.eqb_neq _ _) D).
 unfold StateNextCondition.hit. rewrite (RobMask.on_trace _ _ _ _ _ L I E).
 unfold RobMask.writes. rewrite P,F,Irq,S0,A,Z.mod_small by lia.
 rewrite Z.eqb_refl,(proj2 (Z.eqb_neq r 0) ltac:(lia)),(proj2 (Z.ltb_lt r 32) ltac:(lia)). reflexivity.
Qed.
Lemma writer init env s j h r p b a d:
 DutTrace.legal init env s j -> retired s j h -> 0<r<32 ->
 StqFastTypeQBBirth.branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 StqFastTypeQBDSample.sampling env s a b d p -> SpecMap.hit (fst(s p)) r b=true ->
 CsrIrq.taken (fst(s j))=false -> RobFlags.exceptions (fst(s j)) h=false ->
 CsrPathIqSampled.writes env s j h r p b.
Proof.
 intros L J B G Sa X Irq F. destruct j as [|j];[destruct J;lia|].
 destruct a as [|t];[destruct Sa as [T _];lia|].
 set (n:=RobPhysical.index (fst(s(S j))) h) in *.
 pose proof (proj1 (StqFastTypeQBPaidResident.current _ _ _ _ _ _ G)) as N.
 destruct G as [[T [C U]] I].
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (Frame.at_edge _ _ _ _ Lt) as [f O].
 assert (A:WbRobNonzero.allocated_lane s (S j) n t b).
 { split;[|exact I]. split;[lia|]. exact (conj (proj1 (WbRobEnqueue.selected _ _ _ _ O N I)) U). }
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (RobSpan.spec _ _ H) as [Z Q]. assert (K:(h<8)%nat) by (destruct J;lia).
 split;[exact J|]. split;[exact K|]. split;[|exists t,d;auto].
 apply (hit _ _ _ _ _ _ L K B (proj2 (Q h) (proj2 J)) Irq F).
 unfold GprOrigin.source. fold n.
 rewrite (replay _ _ _ _ _ _ _ L N A ltac:(intros q Y;exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) (proj1 (C q Y))))).
 exact (encode _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ Lt) (proj1 (proj1 I)) Sa X).
Qed.
End CsrPathIqPaid.
