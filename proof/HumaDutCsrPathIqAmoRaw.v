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
From Huma Require Import HumaDutStqFastTypeAluVector HumaDutNpc.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutCsrPathIqAmoKind HumaDutCsrPathIqAmoAddr HumaDutGprOpFlow HumaDutGprOpPins
 HumaDutGprPositiveFlow HumaDutGprPositivePins HumaDutGprPositiveOp HumaDutGprPositiveMask HumaDutGprPermitPins HumaDutGprPermitTree.
Module CsrPathIqAmoRaw.
Import StqFastTypeGate StqFastTypeEval StqFastTypeTree.
Lemma typed d st x p: observed d st -> StqFastTypeTree.checked (row_at cells) x ->
 CsrPathIqAmoKind.checked (bits x)=true -> CsrPathIqAmoKind.member (bits x) p=true ->
 code st (queue x)=47 -> flag st p=true -> PhysicalGuard.read d st (id (valid x)) true ->
 StqWrite.cut (word st (id (raw x))) 0 5=18.
Proof.
 intros H (Q&T&_&D&_) C Y O X V.
 destruct (CsrPathIqAmoKind.vector _ _ H _ Q p O X _ T C) as (z&P&_&F).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.

 specialize (F Y). rewrite F in G.
 assert (M:good d st 5 (op (raw x)) 18).
 { split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V. reflexivity. }
 rewrite (MatchFtqBus.same _ _ _ _ _ M). reflexivity.
Qed.
Lemma func d st q p l:observed d st -> atwidth q 43 ->
 drives l 7 (band (GprPositivePins.piece q 36 7) (GprPositiveMask.spread7 (op p))) ->
 PhysicalGuard.read d st (id p) true -> pick st 5 (t q 43 38)<>2 ->
 StqWrite.cut (StqWrite.cut (word st (id l)) 0 7) 2 5<>2.
Proof.
 intros H Q F7 V N.
 destruct (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as [N7 E7].
 set (v:=pick st 7 (t q 43 36)) in *.
 assert (A:word st (id l)=v).
 { refine (MatchFtqBus.same d st _ _ _ (conj N7 _)).
   apply (compute _ _ H _ _ _ _ _ _ F7).
   apply Pack.resize_same;[lia|exact N7|]. unfold ev,band,GprPositiveMask.spread7,op,node,join,RV.cast.
   cbn [evalExpr sfbits]. unfold ev in E7. unfold PhysicalGuard.read in V. rewrite E7,V.
   change (value 7 (Z.land (v mod 2^7 mod 2^7) (Z.ones 7))=value 7 v).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N7) by lia. }
 rewrite A,(StqWrite.cut_zero v 7 ltac:(lia)),(Z.mod_small _ _ N7) by lia.
 change (MatchExtract.cut (bitSlice (word st (id q)) 36 (36+7)) 2 5<>2).
 rewrite (MatchExtract.nested _ 36 7 2 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). exact N.
Qed.
Lemma ports i:(i<8)%nat ->
 queue (StqFastTypePins.port i)=GprPermitTree.queue (GprPermitPins.port i) /\
 valid (StqFastTypePins.port i)=GprPermitTree.valid (GprPermitPins.port i) /\
 id (raw (StqFastTypePins.port i))=GprOpFlow.raw GprOpFlow.Kind i.
Proof. intro I. do 8 (destruct i;[repeat split;reflexivity|]);lia. Qed.
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 StqWrite.cut (word st (GprPositiveFlow.raw GprPositiveFlow.Rd i)) 0 6=32 ->
 StqWrite.cut (word st (GprOpFlow.raw GprOpFlow.Kind i)) 0 5=18 /\
 StqWrite.cut (StqWrite.cut (word st (GprOpFlow.raw GprOpFlow.Fn7 i)) 0 7) 2 5<>2.
Proof.
 intros H I A. destruct (ports _ I) as (Q&V&R).
 destruct (CsrPathIqAmoAddr.address d st H _ _ (GprPermitPins.each _ I) (GprPositivePins.mux _ I)
   (proj2 (GprPositivePins.wires _ I)) (CsrPathIqAmoAddr.wiring _ I) A) as (C&E&F&U).
 rewrite <-Q in C,U. rewrite <-V in E.
 destruct (CsrPathIqAmoKind.pins _ I) as [T M]. split.
 - rewrite <-R. exact (typed _ _ _ _ H (StqFastTypePins.each _ I) T M C F E).
 - destruct (GprOpPins.verified _ I) as (_&_&_&_&_&P).
   exact (func _ _ _ _ _ H (proj1 (StqFastTypePins.each _ I)) P E U).
Qed.
End CsrPathIqAmoRaw.
