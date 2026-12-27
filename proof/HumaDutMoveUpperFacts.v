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
From Huma Require Import HumaDutMoveFlow HumaDutMoveLatch HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource HumaDutTrapLogic HumaDutCsrIrq HumaDutGprPermitPins HumaDutMatchFtqLogic HumaDutNpcDeepFlow HumaDutNpcDeepBundle HumaDutNpcDeepVector.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypePins HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutMoveShape HumaDutMoveImmediate HumaDutMoveRaw HumaDutNpcNextIndirect HumaDutNpcDeepPins HumaDutNpcDeepDecode HumaDutNpcDeepFormats HumaDutStqFastTypeEval.
From Huma Require Import HumaDutMoveUpperRaw HumaDutNpcDeepSrcFlow HumaDutWbRobGroup.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module MoveUpperFacts.
Import MatchPipe MatchDecodeBus MatchExtract GprOrigin NpcDeepFlow.
Module Fault:=StqFastTypeFault.
Module Src:=NpcDeepSrcFlow.
Definition safe x k a b f:=MoveUpperRaw.u (x mod 128) -> f=0 -> k=3 /\ (a=0 \/ b=0).
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw Kind i)) 5)
 (slice st (single (Src.raw Src.Src i)) 1) (slice st (single (MoveFlow.raw i)) 6)
 (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I O B.
 pose proof (MoveUpperRaw.fields _ _ i H I) as Y.
 unfold StqFastTypeGate.code,StqFastTypeEval.accepts,NpcDeepFormats.insn,pick,t in Y.
 cbv beta zeta in Y. cbn [offset Bus.key] in Y.
 rewrite (proj2 (proj2 (MoveRaw.checked i I))) in Y.
 change (MoveUpperRaw.u (StqWrite.cut (word st (queue_key i)) 11 32 mod 128)) in O.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in O.
 change (MoveUpperRaw.u (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)) in O.
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in O.
 destruct (Y O (proj2 (Z.eqb_eq _ _) B)) as [K M].
 rewrite (proj2 (StqFastTypeAlu.ids _ I)) in K.
 split;[exact (eq_trans (NpcDeepBundle.raw_field d st i Kind H I) K)|].
 destruct M as [M|M].
 - left. change (StqWrite.cut (word st (id (Src.pin i))) 0 1=0). rewrite M. reflexivity.
 - right. change (StqWrite.cut (word st (id (MoveRaw.out (MoveRaw.lane i)))) 0 6=0). rewrite M. reflexivity.
Qed.
Lemma zero:safe 0 0 0 0 0. Proof. intros [B|B];discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (fst (fst (decoded st i))) (db Kind st i) (Src.db Src.Src st i) (MoveFlow.db st i) (Fault.db st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (latchD _ _ _ _ _ Kind L I),(Src.latchD _ _ _ _ _ Src.Src L I),(MoveFlow.latchD _ _ _ _ _ L I),(Fault.latchD _ _ _ _ _ L I);
   pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as U;unfold MatchReplay.at_cycle in U;rewrite U.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Definition obey x k m f:=MoveUpperRaw.u (x mod 128) -> f=0 -> k=3 /\ m=0.
Lemma sent start env s j i:DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in
 obey (GprOriginMatch.insn z) (cut z 109 5) (cut z 132 1) (cut z 8 1).
Proof.
 intros L I. change (obey (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i)))))
   (wb Kind (fst (s j)) i) (snd (StateNextInput.packet (fst (s j)) i)) (Fault.wb (fst (s j)) i)).
 assert (Z:obey 0 0 0 0) by (intros [B|B];discriminate).
 revert L. induction j as [|j IH];intro L;
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ Kind L I),
     (StateNextSource.update _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I).
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). exact Z.
 - destruct (powered _);[|exact Z]. destruct (take_rename _).
   + intros O B. destruct (decoded_ok _ _ _ _ _ L I O B) as [K M].
     split;[exact K|]. destruct (StateNextInput.elim _ _) eqn:T;[|reflexivity].
     destruct (Frame.at_edge _ _ _ _ L) as [d H].
     destruct (MoveShape.forced _ _ H _ I T) as (X & _ & _ & Y).
     destruct M as [M|M];congruence.
   + rewrite (latchR _ _ _ _ _ Kind L I),(StateNextSource.hold _ _ _ _ _ L I),(Fault.latchR _ _ _ _ _ L I).
     pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as A. unfold MatchReplay.at_cycle in A. rewrite A.
     exact (IH (DutEdge.previous _ _ _ _ L)).
Qed.
End MoveUpperFacts.
