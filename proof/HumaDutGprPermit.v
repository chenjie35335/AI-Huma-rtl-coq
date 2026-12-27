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
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutMatchRoutes.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutPipelineTransport.
Module GprPermit.
Import GprPermitFlow GprPermitEval GprPermitTree MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Definition safe x v := excluded (x mod 128) -> v=0.
Definition obey z := safe (GprOriginMatch.insn z) (get z Permit).
Lemma ids i : (i<8)%nat ->
  id (queue (GprPermitPins.port i))=queue_key i /\ id (permit (GprPermitPins.port i))=raw i.
Proof. do 8 (destruct i;[auto|]);lia. Qed.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
  safe (fst (fst (queued st i))) (slice st (single (raw i)) 1).
Proof.
  intros H I X. destruct (ids _ I) as [Q P].
  unfold slice,single. cbn [pin_id lo]. rewrite <- P.
  assert (C:excluded (code st (queue (GprPermitPins.port i)))).
  { change (excluded (cut (word st (queue_key i)) 11 32 mod 128)) in X.
    change (excluded (cut (word st (id (queue (GprPermitPins.port i)))) 11 7)).
    rewrite Q. change (excluded (cut (word st (queue_key i)) 11 32 mod 2^7)) in X.
    rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in X.
    change (excluded (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)) in X.
    rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in X. exact X. }
  change (cut (word st (id (permit (GprPermitPins.port i)))) 0 1 = 0).
  rewrite (GprPermitEval.decode _ _ _ H (GprPermitPins.each _ I) C). reflexivity.
Qed.
Lemma reset0 start env s j : DutTrace.legal start env s j -> powered (env O)=false.
Proof.
  intros (b & i & o & t & _ & _ & _ & _ & _ & [_ Q] & _).
  change (sfind 2 (env O)=value 1 0) in Q. unfold powered,flag,word. rewrite Q. reflexivity.
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  obey (word (fst (s j)) (in_key i)).
Proof.
 exact (PipelineTransport.send 0 (fun st l=>slice st (single (raw l)) 1) db rb wb safe
    (fun _=>eq_refl) raw_ok latchD latchR dispatch start env s j i).
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by (intro;reflexivity).
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
Theorem no_write start env snapshots j i :
  DutTrace.legal start env snapshots j ->
  (let x:=GprOriginMatch.insn (GprOrigin.source snapshots j i) in x mod 128=35 \/ x mod 128=99) ->
  get (GprOrigin.source snapshots j i) Permit=0.
Proof. intro L. exact (row _ _ _ _ (RobPhysical.index (fst (snapshots j)) i) L). Qed.
Corollary destination start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  (let x:=GprOriginMatch.insn (GprOrigin.source snapshots (S j) i) in x mod 128=35 \/ x mod 128=99) ->
  GprCommit.destination (fst (snapshots (S j))) i=0.
Proof.
  intros L I X. rewrite (GprOrigin.exact_destination _ _ _ _ _ L I).
  unfold GprOrigin.destination. rewrite (no_write _ _ _ _ _ L X). reflexivity.
Qed.
End GprPermit.
