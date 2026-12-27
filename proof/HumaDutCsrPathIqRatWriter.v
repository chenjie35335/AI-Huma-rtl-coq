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
Module CsrPathIqRatWriter.
Import GprOriginCert WbRobRetained CsrPathOldLaunch CsrPathOldLookup StateNextPushPayload.
Lemma address init env s t i p : DutTrace.legal init env s t -> (i<8)%nat ->
 window env s t i p -> GprOrigin.get (WbRobOrdinary.packet s t i) Address=rd (fst(s p)) i.
Proof.
 intros L I. change (window env s t i p -> GprPositiveFlow.wb GprPositiveFlow.Rd (fst(s t)) i=rd (fst(s p)) i).
 induction t as [|t IH];intros (B&R&Z&V&D&U);[lia|].
 rewrite (GprPositiveFlow.dispatch _ _ _ _ _ _ L I).
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,Z. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   assert (W:0<=rd (fst(s(S t))) i<33) by
     (pose proof (range _ _ _ _ _ L I V D);lia).
   assert (Y:GprPositiveFlow.dec GprPositiveFlow.Rd i=ReadZero.id (CsrPathOldTree.addr i)) by (do 8 (destruct i;[reflexivity|]);lia).
   change (StqWrite.cut (word (fst(s(S t))) (GprPositiveFlow.dec GprPositiveFlow.Rd i)) 0 6=rd (fst(s(S t))) i).
   rewrite Y,StqWrite.cut_zero by lia. unfold rd in *. apply Z.mod_small. lia.
 - destruct (U (S t) ltac:(lia)) as [A G]. rewrite A,G,(GprPositiveFlow.latchR _ _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)).
   split;[lia|]. refine (conj R (conj Z (conj V (conj D _)))). intros q Q. apply U;lia.
Qed.
Theorem evidence init env s j i : DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in Reclaim.enabled st i=true ->
 0<Dest.dest st i<33 /\
 exists t m p, CsrPathOldRelease.launched env s (S j) i t m p /\
 Dest.dest st i=rd (fst(s p)) m /\ released st i=old (fst(s p)) m.
Proof.
 intros L I st A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (n:=RobPhysical.index st i).
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)).
 assert (F:GprOrigin.get (GprOrigin.source s (S j) i) Permit=1 /\
   GprOrigin.get (GprOrigin.source s (S j) i) Suppress<>1).
 { rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I).
   unfold Reclaim.enabled in A. rewrite (RobFlags.evaluate d st H _ _ I (RobFlags.checked _ I)),
   (RobMask.mask_bit d st H _ I) in A. unfold RobFlags.allowed in A.
   rewrite !andb_true_iff,!negb_true_iff in A. destruct A as [[[[R W] E] N] U].
   exact (conj (proj1 (Z.eqb_eq _ _) W) (proj1 (Z.eqb_neq _ _) U)). }
 assert (Y:released st i=CsrPathOldReplay.old (GprOrigin.source s (S j) i)).
 { change (released st i=CsrPathOldReplay.old (GprOrigin.replay s (S j) n)). rewrite <- (CsrPathOldReplay.history _ _ _ _ _ L B).
   change (bitSlice (word st (Dest.row i)) 88 95=CsrPathOldEdge.stored st n).
   rewrite (RobPhysical.read _ st _ H (RobCursor.on_trace _ _ _ _ L) I).
   exact (SqNextFields.read _ _ H (n mod 8) (n/8) 88 (CsrPathOldCert.key n) 7
     ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;lia) eq_refl). }
 pose proof (GprOrigin.read _ _ _ _ _ Address L I) as RD.
 change (Dest.dest st i=GprOrigin.get (GprOrigin.source s (S j) i) Address) in RD.
 destruct F as [W U]. assert (NZ:GprOrigin.source s (S j) i<>0) by (intro K;rewrite K in W;discriminate).
 destruct (CsrPathAllocation.lifetime _ _ _ _ n L B NZ) as (t&m&Z&D).
 pose proof (GprLastOp.allocated _ _ _ _ n t m L B Z NZ) as Q.
 change (GprOrigin.source s (S j) i=WbRobOrdinary.packet s t m) in Q.
 rewrite Q in W,U,Y,RD. pose proof (proj1 (proj1 Z)) as T.
 pose proof (proj1 (proj1 (proj2 Z))) as M.
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as P.
 destruct (trace _ _ _ _ _ P M W U) as (p&X&E).
 rewrite (address _ _ _ _ _ _ P M X) in RD.
 split;[|exists t,m,p;exact (conj (conj Z (conj X D)) (conj RD (eq_trans Y E)))].
 rewrite RD. destruct X as (Pos&_&_&V&K&_). destruct p;[lia|].
 exact (range _ _ _ _ _ (prefix _ _ _ _ (S p) P ltac:(lia)) M V K).
Qed.
End CsrPathIqRatWriter.
