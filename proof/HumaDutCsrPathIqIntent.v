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
 HumaDutCsrPathOldInduct HumaDutCsrPathWawInduct HumaDutSpecTimeline HumaDutReclaim HumaDutRobMask.
From Huma Require Import HumaDutCsrPathMarkerReplay HumaDutCsrPathFreeClaim HumaDutCsrPathFreeTag
 HumaDutStateNextWindow HumaDutStateNextArray HumaDutStateNextPoolHistory HumaDutStateNextDepth HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathOldRelease HumaDutCsrPathOldReplay HumaDutCsrPathOldLookup
 HumaDutCsrPathOldCert HumaDutCsrPathOldEdge HumaDutCsrPathOldLaunch HumaDutCsrPathOldTree HumaDutSqNextFields
 HumaDutGprPositiveFlow HumaDutGprOrigin HumaDutGprOriginCert HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqRatWriter HumaDutCsrPathIqHit HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBFireRoute HumaDutSpecMap HumaDutPc HumaDutWbRobGeneration HumaDutWbRobCommit HumaDutSpecCommit.
Module CsrPathIqIntent.
Import GprOriginCert WbRobRetained CsrPathOldLaunch CsrPathOldLookup MatchDecodeBus.
Lemma fp d st m : observed d st -> (m<8)%nat ->
 StateNextInput.disabled st m=false -> GprPositiveFlow.db GprPositiveFlow.Fp st m<>1.
Proof.
 intros H M X.
 assert (K:ReadZero.id (StateNextFresh.fp (StateNextFresh.port m))=
    GprPositiveFlow.dec GprPositiveFlow.Fp m) by (do 8 (destruct m;[reflexivity|]);lia).
 pose proof (proj1 (StateNextInput.ports_ok _ M)) as T.
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ T)) as R.
 unfold StateNextInput.disabled,flag in X. rewrite K in R,X.
 change (StqWrite.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Fp m)) 0 1<>1).
 rewrite StqWrite.cut_zero,Z.mod_small by lia. exact (proj1 (Z.eqb_neq _ _) X).
Qed.
Definition request z r :=
 GprOrigin.get z Permit=1 /\ GprOrigin.get z Suppress<>1 /\ GprOrigin.get z Address=r.
Lemma command init env s t m p :
 DutTrace.legal init env s t -> (m<8)%nat -> window env s t m p ->
 request (WbRobOrdinary.packet s t m) (rd (fst(s p)) m).
Proof.
 intros L I W. split;[|split;[|exact (CsrPathIqRatWriter.address _ _ _ _ _ _ L I W)]].
 - change (GprPermitFlow.wb (fst(s t)) m=1).
   induction t as [|t IH];destruct W as (B&R&T&V&F&Y);[lia|].
   rewrite (GprPermitFlow.dispatch _ _ _ _ _ L I).
   destruct (Nat.eq_dec p (S t)) as [->|N].
   + now rewrite R,T.
   + destruct (Y (S t) ltac:(lia)) as [U D].
     rewrite U,D,(GprPermitFlow.latchR _ _ _ _ _ L I).
     apply (IH (DutEdge.previous _ _ _ _ L)).
     split;[lia|]. refine (conj R (conj T (conj V (conj F _)))). intros q Q. apply Y;lia.
 - change (GprPositiveFlow.wb GprPositiveFlow.Fp (fst(s t)) m<>1).
   induction t as [|t IH];destruct W as (B&R&T&V&F&Y);[lia|].
   rewrite (GprPositiveFlow.dispatch _ _ _ _ _ _ L I).
   destruct (Nat.eq_dec p (S t)) as [->|N].
   + rewrite R,T. destruct (Frame.at_edge _ _ _ _ L) as [d H]. exact (fp _ _ _ H I F).
   + destruct (Y (S t) ltac:(lia)) as [U D].
     rewrite U,D,(GprPositiveFlow.latchR _ _ _ _ _ _ L I).
     apply (IH (DutEdge.previous _ _ _ _ L)).
     split;[lia|]. refine (conj R (conj T (conj V (conj F _)))). intros q Q. apply Y;lia.
Qed.
Lemma encode init env s t m p d r :
 DutTrace.legal init env s t -> (m<8)%nat -> StqFastTypeQBDSample.sampling env s (S t) m d p ->
 SpecMap.hit (fst(s p)) r m=true -> request (WbRobOrdinary.packet s t m) r.
Proof.
 intros L I (B&R&T&_&Y&_) E.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [f H].
 destruct (CsrPathIqHit.launch _ _ _ _ H I E) as (_&V&F&<-).
 apply (command _ _ _ _ _ _ L I).
 split;[lia|]. refine (conj R (conj T (conj V (conj F _)))). intros q Q. apply Y;lia.
Qed.
End CsrPathIqIntent.
