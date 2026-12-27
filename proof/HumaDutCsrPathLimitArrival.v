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
From Huma Require Import HumaDutCsrPathMarkerReplay HumaDutCsrPathOldRelease HumaDutCsrPathLimitSum
 HumaDutCsrPathExtraRetire.
Module CsrPathLimitArrival.
Import CsrPathOldLaunch WbRobRetained GprOriginCert CsrPathLimitSum.
Lemma written init env s t m p:
 DutTrace.legal init env s t -> (m<8)%nat -> window env s t m p ->
 CsrPathMarkerReplay.marker (WbRobOrdinary.packet s t m) = Z.b2z (StateNextInput.elim (fst(s p)) m).
Proof.
 intros L I W. change (snd (StateNextInput.packet (fst(s t)) m)=Z.b2z (StateNextInput.elim (fst(s p)) m)).
 induction t as [|t IH];destruct W as (B&R&Q&E&F&A);[lia|].
 rewrite (StateNextSource.update _ _ _ _ _ L I). destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,Q.  reflexivity.
 - destruct (A (S t) ltac:(lia)) as [Y Z]. rewrite Y,Z,(StateNextSource.hold _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)).
   split;[lia|]. refine (conj R (conj Q (conj E (conj F _)))). intros q J. apply A;lia.
Qed.
Definition bound st v i:=aliases st v + older st i.
Theorem retired init env s k i:DutTrace.legal init env s (S k) -> (i<8)%nat ->
 let st:=fst(s(S k)) in Reclaim.enabled st i=true -> RobFlags.on st i 87=true ->
 exists t m p,CsrPathOldRelease.launched env s (S k) i t m p /\
 StateNextInput.elim (fst(s p)) m=true /\ Prf.preg st i=StateNextInput.bypass (fst(s p)) m /\
 bound (fst(s p)) (Prf.preg st i) m<=6.
Proof.
 intros L I st Y E0. unfold st in Y,E0 |- *.
 change ((StqWrite.cut (word (fst(s(S k))) (Dest.row i)) 87 1=?1)=true) in E0.
 rewrite (CsrPathMarkerReplay.read _ _ _ _ _ L I) in E0. apply Z.eqb_eq in E0.
 destruct (Frame.at_edge _ _ _ _ L) as [d O].
 unfold Reclaim.enabled in Y. rewrite (RobFlags.evaluate d _ O _ _ I (RobFlags.checked _ I)),
   (RobMask.mask_bit d _ O _ I) in Y. unfold RobFlags.allowed in Y.
 rewrite !andb_true_iff,!negb_true_iff in Y. destruct Y as [[[[R W] E] N] U].
 apply Z.eqb_eq in W. apply Z.eqb_neq in U.
 assert (F:GprOrigin.get (GprOrigin.source s (S k) i) Permit=1 /\
   GprOrigin.get (GprOrigin.source s (S k) i) Suppress<>1).
 { rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I).
   exact (conj W U). }
 clear W U. destruct F as [W U].
 set (n:=RobPhysical.index (fst(s (S k))) i).
 assert (B:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)).
 assert (NZ:GprOrigin.source s (S k) i<>0) by (intro J;rewrite J in W;discriminate).
 destruct (CsrPathAllocation.lifetime _ _ _ _ n L B NZ) as (t&m&A&D).
 pose proof (GprLastOp.allocated _ _ _ _ n t m L B A NZ) as Q.
 change (GprOrigin.source s (S k) i=WbRobOrdinary.packet s t m) in Q.
 rewrite Q in W,U. pose proof (proj1 (proj1 A)) as T.
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as P.
 destruct (trace init env s t m P M W U) as (p&V&Z).
 rewrite Q,(written _ _ _ _ _ _ P M V) in E0.
 assert (K:StateNextInput.elim (fst(s p)) m=true) by (destruct (StateNextInput.elim _ _);[reflexivity|discriminate]).
 exists t,m,p. split;[exact (conj A (conj V D))|]. split;[exact K|].
 rewrite (OriginTag.physical _ _ _ _ _ L I),Q,(CsrPathExtraRetire.written _ _ _ _ _ _ P M V).
 unfold SpecTimeline.allocation. rewrite K. split;[reflexivity|].
 pose proof (prefix _ _ _ _ p P (proj2 (proj1 V))) as LP. destruct (Frame.at_edge _ _ _ _ LP) as [d1 H1].
 exact (CsrPathLimitSum.bound _ _ H1 _ M K).
Qed.
End CsrPathLimitArrival.
