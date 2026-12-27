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
From Huma Require Import HumaDutGprOpPins HumaDutGprLastImmPins HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutGprOpFlow HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutNpcDeepVector HumaDutNpcDeepInverse HumaDutNpcDeepRaw
  HumaDutNpcDeepFlow HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate
  HumaDutStqFastTypeAlu HumaDutStqFastTypeLink HumaDutGprOriginMatch HumaDutNpcDeepFormats
  HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutMatchRoutes HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
Module NpcDeepBundle.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus NpcDeepFlow.
Definition immediate x :=
  if x mod 128 =? 99 then NpcNextDirect.offset_b x
  else if x mod 128 =? 103 then NpcNextIndirect.immediate x
  else NpcNextDirect.offset_j x.
Definition safe x ty imm fn := NpcDeepInverse.branch ty=true ->
  NpcDeepVector.legal (x mod 128) /\ ty=NpcDeepRaw.classify (x mod 128) /\
  imm=immediate x /\ (x mod 128=99 -> fn=LoadHistory.funct3 x).
Lemma raw_field d st i e : observed d st -> (i<8)%nat ->
 slice st (single (raw e i)) (length e) = word st (raw e i).
Proof.
  intros H I. change (StqWrite.cut (word st (raw e i)) 0 (length e)=word st (raw e i)).
  rewrite StqWrite.cut_zero by (destruct e;cbn [length];lia). apply Z.mod_small.
  destruct e.
  - cbn [raw length]. rewrite <- (proj2 (StqFastTypeAlu.ids _ I)).
    destruct (StqFastTypePins.each _ I) as (_&_&_&A&_).
    exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))).
  - destruct (GprOpPins.verified _ I) as (_&_&_&_&A&_).
    exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))).
  - destruct (NpcDeepPins.verify _ I) as (_&_&_&_&_&_&_&_&_&_&_&_&_&A).
    exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))).
Qed.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw Kind i)) (length Kind))
   (slice st (single (raw Imm i)) (length Imm)) (slice st (single (raw Fn3 i)) (length Fn3)).
Proof.
  intros H I. rewrite (raw_field _ _ i Kind H I),(raw_field _ _ i Imm H I),(raw_field _ _ i Fn3 H I).
  set (v:=StqFastTypePins.port i). set (q:=StqFastTypeTree.queue v).
  destruct (StqFastTypeAlu.ids _ I) as [Q A]. fold v q in Q,A.
  change (safe (cut (word st (queue_key i)) 11 32) (word st (StqFastTypeFlow.raw i))
    (word st (raw Imm i)) (word st (raw Fn3 i))).
  rewrite <- A,<- Q. intro C.
  destruct (NpcDeepInverse.decode _ _ _ H I C) as [K V].
  destruct (NpcDeepRaw.fields _ _ _ H I K V) as (T & J & F).
  fold v q in K,T,J,F.
  assert (R:cut (word st (id q)) 11 32 mod 128=StqFastTypeGate.code st q).
  { rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
    exact (MatchExtract.nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
  unfold immediate. rewrite R. refine (conj K (conj T (conj J _))). intro B. cbn [raw]. rewrite (F B).
  symmetry. exact (MatchExtract.nested _ 11 32 12 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma zero : safe 0 0 0 0.
Proof. intros C. discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (fst (fst (decoded st i))) (db Kind st i) (db Imm st i) (db Fn3 st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (latchD _ _ _ _ _ Kind L I),(latchD _ _ _ _ _ Imm L I),(latchD _ _ _ _ _ Fn3 L I);
   pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as U;unfold MatchReplay.at_cycle in U;rewrite U.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Definition obey z := safe (GprOriginMatch.insn z) (StqFastTypeLink.kind z) (cut z 58 32) (cut z 97 3).
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 obey (word (fst (s j)) (in_key i)).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i)))))
   (wb Kind (fst (s j)) i) (wb Imm (fst (s j)) i) (wb Fn3 (fst (s j)) i)).
 pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ Kind L I),
     (dispatch _ _ _ _ _ Imm L I),(dispatch _ _ _ _ _ Fn3 L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ Kind L I),(latchR _ _ _ _ _ Imm L I),(latchR _ _ _ _ _ Fn3 L I).
   match goal with |- safe _ ?v ?f ?x => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) v f x) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
Import GprOrigin.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by (intros C;discriminate).
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
End NpcDeepBundle.
