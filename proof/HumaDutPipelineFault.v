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
Module PipelineFault.
Import MatchPipe MatchDecodeBus MatchExtract.
Module Fault := StqFastTypeFault.
Section Flow.
Variables (raw db rb wb:State->nat->Z) (safe:Z->Z->Z->Prop).
Hypothesis zero:safe 0 0 0.
Hypothesis raw_ok:forall d st i, observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (raw st i) (slice st (Loc (queue_key i) 10) 1).
Hypothesis latchD:forall start env s j i,
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst(s j) in db (fst(s(S j))) i =
 if powered (env j) then if take_decode st then raw st i else db st i else 0.
Hypothesis latchR:forall start env s j i,
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 rb (fst(s(S j))) i=wb (fst(s j)) i.
Hypothesis dispatch:forall start env s j i,
 DutTrace.legal start env s j -> (i<8)%nat ->
 let st:=fst(s j) in wb st i =
 if powered (env j) then if take_rename st then db st i else rb st i else 0.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (wb (fst(s j)) i) (Fault.wb (fst(s j)) i).
Proof.
 refine (PipelineTransport.send (0,0)
   (fun st l=>(raw st l,slice st (Loc (queue_key l) 10) 1))
   (fun st l=>(db st l,Fault.db st l)) (fun st l=>(rb st l,Fault.rb st l))
   (fun st l=>(wb st l,Fault.wb st l)) (fun x p=>safe x (fst p) (snd p))
   zero raw_ok _ _ _ start env s j i).
 - intros a e t k l L I. cbv zeta. rewrite (latchD _ _ _ _ _ L I),(Fault.latchD _ _ _ _ _ L I).
   destruct (powered (e k)),(take_decode (fst(t k)));reflexivity.
 - intros a e t k l L I. cbv zeta. rewrite (latchR _ _ _ _ _ L I),(Fault.latchR _ _ _ _ _ L I). reflexivity.
 - intros a e t k l L I. cbv zeta. rewrite (dispatch _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I).
   destruct (powered (e k)),(take_rename (fst(t k)));reflexivity.
Qed.
End Flow.
End PipelineFault.
