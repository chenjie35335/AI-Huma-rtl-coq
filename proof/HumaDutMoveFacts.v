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
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
Module MoveFacts.
Import MatchPipe MatchDecodeBus MatchExtract GprOrigin NpcDeepFlow.
Module Fault:=StqFastTypeFault.
Definition safe x k v fn f:=x mod 128=19 -> f=0 -> k=3 /\ v=NpcNextIndirect.immediate x /\ fn=bitSlice x 12 15.
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw Kind i)) 5) (slice st (single (raw Imm i)) 32) (slice st (single (raw Fn3 i)) 3) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I O B.
 pose proof (MoveImmediate.fields _ _ i H I) as Y.
 unfold StqFastTypeGate.code,StqFastTypeEval.accepts,NpcDeepFormats.insn,pick,t in Y.
 cbv beta zeta in Y. cbn [offset Bus.key] in Y.
 rewrite (proj2 (proj2 (MoveRaw.checked i I))) in Y.
 change (StqWrite.cut (word st (queue_key i)) 11 32 mod 128=19) in O.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in O.
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=19) in O.
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in O.
 destruct (Y O (proj2 (Z.eqb_eq _ _) B)) as [K [M F]].
 rewrite (proj2 (StqFastTypeAlu.ids _ I)) in K.
 refine (conj (eq_trans (NpcDeepBundle.raw_field d st i Kind H I) K)
   (conj (eq_trans (NpcDeepBundle.raw_field d st i Imm H I) M) _)).
 - exact (eq_trans (NpcDeepBundle.raw_field d st i Fn3 H I)
     (eq_trans F (eq_sym (MatchExtract.nested (word st (queue_key i)) 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))))).
Qed.
Lemma zero:safe 0 0 0 0 0. Proof. discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (fst (fst (decoded st i))) (db Kind st i) (db Imm st i) (db Fn3 st i) (Fault.db st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (latchD _ _ _ _ _ Kind L I),(latchD _ _ _ _ _ Imm L I),(latchD _ _ _ _ _ Fn3 L I),(Fault.latchD _ _ _ _ _ L I);
   pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as U;unfold MatchReplay.at_cycle in U;rewrite U.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent_fields start env s j i:DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in
 safe (GprOriginMatch.insn z) (cut z 109 5) (cut z 58 32) (cut z 97 3) (cut z 8 1).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i)))))
   (wb Kind (fst (s j)) i) (wb Imm (fst (s j)) i) (wb Fn3 (fst (s j)) i) (Fault.wb (fst (s j)) i)).
 pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ Kind L I),
     (dispatch _ _ _ _ _ Imm L I),(dispatch _ _ _ _ _ Fn3 L I),(Fault.dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ Kind L I),(latchR _ _ _ _ _ Imm L I),(latchR _ _ _ _ _ Fn3 L I),(Fault.latchR _ _ _ _ _ L I).
   pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as A. unfold MatchReplay.at_cycle in A. rewrite A.
   exact Hold.
Qed.
Definition obey z:=StqWrite.cut z 132 1=1 -> StqWrite.cut z 8 1=0 ->
 let x:=GprOriginMatch.insn z in x mod 128=19 -> bitSlice x 15 20<>0 /\ bitSlice x 20 32=0 /\ bitSlice x 12 15=0.
Lemma sent start env s t i:DutTrace.legal start env s t -> (i<8)%nat ->
 obey (word (fst (s t)) (in_key i)).
Proof.
 intros L I E B. cbv zeta. intro Op.
 destruct (MoveLatch.trace _ _ _ _ _ L I E) as (p & [P [_ [_ [T _]]]] & J & F).
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L P) as R.
 destruct (Frame.at_edge _ _ _ _ R) as [d H].
 destruct (MoveShape.forced _ _ H _ I T) as [NZ [Z [G _]]].
 pose proof (decoded_ok _ _ _ _ _ R I) as A.
 pose proof (MoveFlow.decoded_ok _ _ _ _ _ R I) as C.
 cbv zeta in A. rewrite <-J,<-F in A,C.
 split.
 - exact (fun X=>NZ (eq_trans (C Op B) X)).
 - destruct (A Op B) as [_ [M K]]. split.
   + apply MoveImmediate.low. exact (eq_trans (eq_sym M) Z).
   + exact (eq_trans (eq_sym K) G).
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by (intro X;discriminate).
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
End MoveFacts.
