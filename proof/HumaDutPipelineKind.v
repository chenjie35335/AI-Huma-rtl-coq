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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutPipelineTransport.
From Huma Require Import HumaDutPipelineFault.
Module PipelineKind.
Import StqFastTypeGate StqFastTypeEval StqFastTypeFlow MatchPipe MatchDecodeBus MatchExtract GprOrigin.
Module Fault := StqFastTypeFault.
Lemma ids i : (i<8)%nat ->
 id (StqFastTypeTree.queue (StqFastTypePins.port i))=queue_key i /\
 id (StqFastTypeTree.raw (StqFastTypePins.port i))=raw i.
Proof. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Section Class.
Variable classes : Z->Z->bool->Prop.
Definition safe x v f := classes (x mod 128) v (f=?0).
Definition blocked z := cut z 8 1.
Definition obey z := safe (GprOriginMatch.insn z) (StqFastTypeLink.kind z) (blocked z).
Hypothesis pins:forall d st i, observed d st -> (i<8)%nat ->
 let p:=StqFastTypePins.port i in let q:=StqFastTypeTree.queue p in
 classes (code st q) (cut (word st (id (StqFastTypeTree.raw p))) 0 5) (accepts st q).
Hypothesis zero:safe 0 0 0.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 5) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I. destruct (ids _ I) as [Q P].
 pose proof (pins _ _ _ H I) as Y.
 unfold code,accepts,pick,t in Y. cbn [offset Bus.key] in Y. rewrite Q,P in Y.
 unfold safe. change (classes (cut (word st (queue_key i)) 11 32 mod 2^7)
    (cut (word st (raw i)) 0 5) (cut (word st (queue_key i)) 10 1=?0)).
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
 change (classes (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)
    (cut (word st (raw i)) 0 5) (cut (word st (queue_key i)) 10 1=?0)).
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). exact Y.
Qed.

Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 obey (word (fst (s j)) (in_key i)).
Proof.
 exact (PipelineFault.sent (fun st l=>slice st (single (raw l)) 5)
   db rb wb safe zero raw_ok latchD latchR dispatch start env s j i).
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by exact zero.
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
Theorem selected start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
 GprOriginCommit.consistent env snapshots j i ->
 safe (MatchReplay.dispatched snapshots j i) (fst (SqNextReplay.selected snapshots j i))
      (blocked (GprOrigin.source snapshots j i)).
Proof.
 intros L I E K. rewrite (GprOriginCommit.dispatched _ _ _ _ _ L I E K).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct j as [|j].
 { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
   discriminate (Retire.unique _ _ _ _ _ R F). }
 rewrite (StqFastTypeLink.selected _ _ _ _ _ P I).
 exact (row _ _ _ _ (RobPhysical.index (fst (snapshots (S j))) i) P).
Qed.
End Class.
End PipelineKind.
