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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprLastImmRaw HumaDutGprLastImmPins HumaDutGprLastElim HumaDutGprLastElimGate HumaDutGprLastElimFlow HumaDutStqFastTypePins HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutGprLastNormal.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module GprLastElimTrace.
Import MatchPipe MatchDecodeBus MatchExtract GprLastElimFlow.
Definition safe x v := x mod 128=51 -> v=0.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 1).
Proof.
  intros H I E.
  assert (A:StqFastTypeGate.code st (StqFastTypeTree.queue (StqFastTypePins.port i))=51).
  { unfold StqFastTypeGate.code,pick,t. cbn [offset Bus.key]. rewrite (proj1 (GprLastNormal.ids _ I)).
    change (StqWrite.cut (word st (queue_key i)) 11 32 mod 2^7=51) in E.
    rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in E.
    change (StqWrite.cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=51) in E.
    rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in E. exact E. }
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ (GprLastImmRaw.imm _ _ H _ I A))) as Q.
  fold (raw i) in Q. change (StqWrite.cut (word st (raw i)) 0 1=0).
  unfold word. rewrite Q. reflexivity.
Qed.
Lemma zero : safe 0 0.
Proof. intro;reflexivity. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (fst (fst (decoded (fst (s (S j))) i))) (db (fst (s (S j))) i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.
   rewrite (latchD _ _ _ _ _ L I);
   match goal with |- safe _ ?v => match type of L with DutTrace.legal _ _ _ ?n => change (safe (fst (fst (decoded (MatchReplay.at_cycle s n) i))) v) end end;
   rewrite (MatchPipeEdge.decode _ _ _ _ _ L I);unfold MatchReplay.at_cycle.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma fresh start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in
 safe (fst (fst (decoded st i))) (slice st (single (fresh_bit i)) 1).
Proof.
  intros L I st E.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (GprLastElimGate.drive _ _ H _ _ (GprLastElim.pins _ I) (decoded_ok _ _ _ _ _ L I E)) as F.
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ F)) as Q. fold st (fresh_bit i) in Q.
  change (StqWrite.cut (word st (fresh_bit i)) 0 1=0). unfold word. rewrite Q. reflexivity.
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in
 safe (GprOriginMatch.insn z) (StqWrite.cut z 132 1).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (wb (fst (s j)) i)).
 pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (fresh _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ L I).
   match goal with |- safe _ ?v => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) v) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
End GprLastElimTrace.
