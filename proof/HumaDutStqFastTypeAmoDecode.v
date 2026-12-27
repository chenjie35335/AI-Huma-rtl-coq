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
From Huma Require Import HumaDutStqFastTypeStore HumaDutStqFastTypeAmoFlow HumaDutStqFastTypeAmoVector HumaDutCsrIrq HumaDutReclaim.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineTransport.
Module StqFastTypeAmoDecode.
Import StqFastTypeAmoVector StqFastTypeTree StqFastTypeGate StqFastTypeAmoFlow.
Definition lane i := nth i [(ReadZero.L 135119 506 161);(ReadZero.L 137634 506 185);(ReadZero.L 140127 506 209);(ReadZero.L 142622 506 233);(ReadZero.L 145160 506 257);(ReadZero.L 147710 507 9);(ReadZero.L 150238 507 33);(ReadZero.L 152738 507 57)] (ReadZero.L 0 0 0).
Lemma wiring i : (i<8)%nat -> let x:=StqFastTypePins.port i in
 id (queue x)=MatchDecodeBus.queue_key i /\ id (lane i)=StqFastTypeAmoFlow.raw i /\
 drives (lane i) 1 (band (tap_expr 1 (t (root (bits x)) 22 11)) (op (valid x))).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Lemma raw_zero d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in plain (code st (queue x)) ->
 word st (id (lane i))=0.
Proof.
 intros H I x P. destruct (wiring i I) as [_ [_ D]].
 destruct (StqFastTypePins.each i I) as [Q [T [A _]]].
 fold x in Q,T,D,A.
 destruct (vector _ _ H _ Q _ T (pins _ I)) as [z [G F]].
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 pose proof (RobFlags.bit_at d st H (t (root (bits x)) 22 11)
   ltac:(split;[exact U|cbn [t offset size];lia])) as J.
 change (ev d st (tap_expr 1 (t (root (bits x)) 22 11))=value 1
    (Z.b2z (bitSlice (word st (id (root (bits x)))) 11 (11+1)=?1))) in J.
 specialize (F P). apply negb_true_iff in F.
 rewrite Reclaim.extract,(MatchFtqBus.same _ _ _ _ _ G),F in J by lia.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ A)) as V.
 assert (Y:rd d st (id (lane i))=value 1 0).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,band,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in J. rewrite J.
   unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in V. rewrite V.
   destruct (flag st (id (valid x)));reflexivity. }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ D))) in Y. unfold word. rewrite Y. reflexivity.
Qed.
Import MatchPipe MatchDecodeBus MatchExtract GprOrigin.
Definition safe x v := x mod 128<>47 -> v=0.
Definition obey z := safe (GprOriginMatch.insn z) (cut z 105 1).
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (Loc (StqFastTypeAmoFlow.raw i) 0) 1).
Proof.
 intros H I. destruct (wiring i I) as [Q [R _]].
 pose proof (raw_zero d st i H I) as Y.
 unfold code,plain,pick,t in Y. cbn [offset Bus.key] in Y. rewrite Q,R in Y.
 unfold safe. change (cut (word st (queue_key i)) 11 32 mod 2^7 <> 47 ->
    cut (word st (StqFastTypeAmoFlow.raw i)) 0 1=0).
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7 <> 47 ->
    cut (word st (StqFastTypeAmoFlow.raw i)) 0 1=0).
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 intro N. rewrite (Y N). reflexivity.
Qed.
Lemma zero : safe 0 0.
Proof. intros _;reflexivity. Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 obey (word (fst (s j)) (in_key i)).
Proof.
 exact (PipelineTransport.send 0 (fun st l=>slice st (Loc (StqFastTypeAmoFlow.raw l) 0) 1)
   db rb wb safe zero raw_ok latchD latchR dispatch start env s j i).
Qed.
Theorem stores start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 let z:=word (fst (s j)) (in_key i) in
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn z))=true ->
 cut z 105 1=0.
Proof.
 intros L I z O. apply (sent _ _ _ _ _ L I).
 pose proof (StqFastTypeStore.store_opcode _ O). unfold z in *. lia.
Qed.
End StqFastTypeAmoDecode.
