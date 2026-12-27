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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits HumaDutStqFastTypeAmoDecode.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoExpose HumaDutStqFastTypeAmoWire HumaDutStqFastTypeAmoCause HumaDutMatchDiagTrace.

From Huma Require Import HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCompact HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeQBWidthSent.

From Huma Require Import HumaDutStqFastTypeQBWidthWire HumaDutStqFastTypeQBWidthGate HumaDutPclenFifoBus.

From Huma Require Import HumaDutStqFastTypeQBWidthRow HumaDutStqStaReg HumaDutStqStaStage HumaDutStq.

From Huma Require Import HumaDutStqFastTypeQBWidthHistory HumaDutStqWrite HumaDutStqUpdate.
Module StqFastTypeQBWidthAccepted.
Import StqStaStage StqFastTypeQBWidthHistory.
Definition test p:=VExprBinOp VBinShr (RV.lit 32 16)
  (VExprBinOp VBinMul (StqUpdate.slice (uop p) 165 0 5) (RV.lit 32 1)).
Definition cert p u v :=
 Stq.at_pin (uop p) 165 /\ Stq.at_pin u 1 /\
 Stq.drives v 1 (test p) /\
 Stq.drives (advance p) 1 (VExprBinOp VBinLAnd (Stq.ref u) (Stq.ref v)).
Lemma pins p : member_port p -> exists u v,cert p u v.
Proof.
 intros [<- | [<- | [<- | []]]].
 - exists (Stq.Pin 53027 508 216),(Stq.Pin 53028 402 663). vm_compute;repeat constructor.
 - exists (Stq.Pin 53047 508 250),(Stq.Pin 53048 419 1037). vm_compute;repeat constructor.
 - exists (Stq.Pin 53067 508 283),(Stq.Pin 53068 442 616). vm_compute;repeat constructor.

Qed.
Lemma mask x : 0<=x<32 ->
 forall d st p, ev d st (StqUpdate.slice (uop p) 165 0 5)=value 5 x ->
 ev d st (RV.resize 1 (test p))=value 1 (Z.b2z (x=?4)).
Proof.
 intros X d st p E.
 unfold ev,test,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
 assert (A:In (Z.to_nat x) (seq 0 32)) by (apply in_seq;lia).
 replace x with (Z.of_nat (Z.to_nat x)) by lia.
 generalize (Z.to_nat x) A. intros i I.
 do 32 (destruct i as [|i];[reflexivity|]). apply in_seq in I. lia.
Qed.
Lemma active d st p : observed d st -> member_port p -> StqWrite.flag_of st (advance p)=true ->
 Z.testbit (word st (Stq.id (uop p))) 2=true.
Proof.
 intros H P V. destruct (pins _ P) as (u&v&A&B&C&D).
 destruct (StqWrite.fragment _ _ H _ 165 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A) as [X Y].
 assert (M:PhysicalGuard.read d st (Stq.id v) (StqWrite.grab st (uop p) 0 5=?4)).
 { apply (compute _ _ H _ _ _ _ _ _ C). exact (mask _ X _ _ _ Y). }
 unfold StqWrite.flag_of in V.
 rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H _ B) M)),
   andb_true_iff,Z.eqb_eq in V.
 pose proof (PclenFifoBus.cut (word st (Stq.id (uop p))) 0 5 2 ltac:(lia) ltac:(lia)) as T.
 unfold StqWrite.grab in V. rewrite (proj2 V) in T. exact (eq_sym T).
Qed.
Theorem exists_route start env s j p :
 DutTrace.legal start env s j -> (0<j)%nat -> member_port p -> StqWrite.flag_of (fst (s j)) (advance p)=true ->
 exists t k,routed env s j p t k.
Proof.
 intros L J P V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (origin _ _ _ _ _ StqFastTypeQBWidthRow.Kind 2 L J P ltac:(cbn;lia))
    (active _ _ _ H P V)) as (t&k&X&_). exists t,k. exact X.
Qed.
End StqFastTypeQBWidthAccepted.
