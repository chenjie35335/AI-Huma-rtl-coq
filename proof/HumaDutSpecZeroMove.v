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
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutMemAlign HumaDutArithmetic HumaDutUpperExecution HumaDutAddImmediate HumaDutArbReplay
 HumaDutNpcNextIndirect HumaDutNpcNextStep HumaDutSeqCompare HumaDutUpper HumaDutRdDecode
 HumaDutRdPlan HumaDutRdLookup HumaDutResult HumaDutResultPath HumaDutExAlu.
From Huma Require Import HumaDutAddProducer HumaDutPrf HumaDutWbRobCommit HumaDutArbResults
 HumaDutRs1Rows HumaDutRs1Decode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute
 HumaDutRead HumaDutReadLanes HumaDutStqDataVersion HumaDutStqDataFold HumaDutReadZero
 HumaDutNpcNextField HumaDutStatusBits.
From Huma Require Import HumaDutAddMove HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus
 HumaDutWbRobFinal HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDonePhysical.
From Huma Require Import HumaDutMoveFlow HumaDutMoveSample HumaDutMoveTree HumaDutStqFastTypeFault
 HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutMatchLatch HumaDutMatchExtract HumaDutStqWrite
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutGprLastOp HumaDutWbRobNonzero HumaDutWbRobOrdinary
 HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutMoveProtected HumaDutRobDonePort HumaDutWbRobSource.
From Huma Require Import HumaDutSpecAligned HumaDutSpecLink HumaDutSpecLast HumaDutMoveLatch HumaDutStqFastTypeReplay HumaDutMoveRename.
From Huma Require Import HumaDutGprPositiveFlow HumaDutGprPositiveReplay HumaDutGprPositiveOp HumaDutStateNextFresh.
From Huma Require Import HumaDutMoveHistory HumaDutSpecZeroTrace HumaDutSpecZero HumaDutSpecFlush.
From Huma Require Import HumaDutMoveRoute.
Module SpecZeroMove.
Import Sequential WbRobRetained.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let prev:=fst (s k).
Let i:=Slots.slot (env (S k)).
Let x:=fetch env s k i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) prev i.
Hypothesis C:Arithmetic.normal env s k i.
Hypothesis Insn:AddProducer.encoding x.
Hypothesis Src:bitSlice x 15 20=0.
Lemma no_elimination: MoveRoute.marker s k i=0.
Proof.
 pose proof (MoveRoute.shape _ _ _ _ L E C (proj1 Insn)) as M.
 pose proof (bitSlice_bounds 132 133 (GprOrigin.source s k i)) as B.
 change (0<=MoveRoute.marker s k i<2) in B.
 assert (N:MoveRoute.marker s k i<>1) by (intro T;exact (proj1 (M T) Src)).
 lia.
Qed.
Hypothesis Data:MoveRoute.regular s k i x.
Theorem value:Arithmetic.value_ok env s k i.
Proof.
 apply (AddProducer.value _ _ _ _ L E C Insn).
 assert (B:MoveRoute.marker s k i<>1) by (rewrite no_elimination;discriminate).
 exact (MoveRoute.produce _ _ _ _ L E C (proj1 Insn) B Data).
Qed.
Theorem priority n:(17<=n<=24 \/ 62<=n<=70)%nat ->
 PhysicalEvent.passes (fst (s (S k))) n.
Proof. intro B. exact (Arithmetic.priority _ _ _ _ L E C n B (fun _=>value)). Qed.
End Trace.
End SpecZeroMove.
