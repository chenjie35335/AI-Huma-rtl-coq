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
Module CsrPathFreeRetire.
Import CsrPathFreeOrigin CsrPathFreeZero WbRobRetained.
Definition clean env (s:nat->IFF) k n :=
 forall t m,WbRobNonzero.allocated_lane s k n t m ->
 forall p,window env s t m p -> ~risk env s p m.
Theorem allocation init env s t m :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) m ->
 writer (WbRobOrdinary.packet s t m) ->
 exists p,window env s t m p /\ (WbRobOwned.rename s t m=0 <-> risk env s p m).
Proof.
 intros L A W. pose proof (proj1 A) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (trace _ _ _ _ _ U M W) as (p&B&X).
 exists p. split;[exact B|]. rewrite X. apply (exact_zero init).
 - exact (prefix _ _ _ _ p U (proj2 (proj1 B))).
 - exact (proj1 (proj1 B)).
 - exact M.
 - exact (CsrPathFreeReq.activated _ _ _ _ _ _ L A B).
Qed.
Theorem nonzero init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let z:=GprOrigin.source s k i in
 Priority.event (env k) (env (S k)) old i ->
 GprOrigin.destination z (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 (forall t m,WbRobNonzero.allocated_lane s k (RobPhysical.index old i) t m ->
   StqWrite.cut (WbRobOrdinary.packet s t m) 132 1=0) ->
 clean env s k (RobPhysical.index old i) -> Prf.preg old i<>0.
Proof.
 intros L old z E D M C. destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 set (n:=RobPhysical.index old i) in *.
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 assert (NZ:z<>0) by (intro R;rewrite R in D;contradiction).
 destruct (CsrPathAllocation.lifetime _ _ _ _ n P B NZ) as (t&m&A&_).
 pose proof (GprLastOp.allocated _ _ _ _ n t m P B A NZ) as Q.
 change (z=WbRobOrdinary.packet s t m) in Q.
 assert (W:writer (WbRobOrdinary.packet s t m)).
 { rewrite <-Q. apply (normal _ _ _ D). rewrite Q. exact (M _ _ A). }
 pose proof (proj1 (proj1 A)) as T.
 destruct (allocation _ _ _ t m (prefix _ _ _ _ (S t) P ltac:(lia)) (proj1 (proj2 A)) W)
    as (p&Y&X).
 intro Z. apply (C t m A p Y). apply (proj1 X).
 assert (R:Prf.preg old i=OriginTag.tag z).
 { destruct k as [|k];[lia|]. exact (OriginTag.physical _ _ _ _ _ P I). }
 rewrite Q in R. exact (eq_trans (eq_sym R) Z).
Qed.
End CsrPathFreeRetire.
