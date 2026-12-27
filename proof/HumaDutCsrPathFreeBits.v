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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
Module CsrPathFreeBits.
Import ArbBus.
Definition req i:=nth i [168027;168267;168372;168514;168732;168889;169049;169210] 0.
Definition key (b:bool) i:=if b then CsrPathFreeValid.valid i else req i.
Definition tap b i:=Tap (key b i) 1 None (if b then 503 else 390) (if b then 707+2*i else 19+i).
Definition lane b i:=Wire 1 (tap b i).
Definition pair b i:=Cat (lane b (S i)) (lane b i).
Definition four b i:=Cat (pair b (S(S i))) (pair b i).
Definition pack b:=Cat (four b 4%nat) (four b O).
Definition bus (b:bool):=if b then L 176844 504 459 else L 176835 392 8.
Lemma wires b:valid (pack b) /\ drives (bus b) 8 (VExprBinOp VBinBOr (expr (pack b)) (RV.lit 8 0)).
Proof. destruct b;split;[vm_compute;repeat constructor;discriminate|vm_compute;reflexivity|vm_compute;repeat constructor;discriminate|vm_compute;reflexivity]. Qed.
Lemma value_at d st b : observed d st -> word st (id (bus b))=val st (pack b).
Proof.
 intro H. destruct (wires b) as [T D].
 destruct (evaluate d st _ H T) as [B X]. change (0<=val st (pack b)<2^8) in B.
 assert (A:rd d st (id (bus b))=value 8 (val st (pack b))).
 { apply (compute _ _ H _ _ _ _ _ _ D). apply resize_same;[lia|exact B|].
   unfold ev in *. cbn [evalExpr]. rewrite X.
   change (value 8 (Z.lor (((val st (pack b)) mod 2^8) mod 2^8) 0)=value 8 (val st (pack b))).
   rewrite Z.lor_0_r,!(Z.mod_small _ _ B). reflexivity. }
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in A.
 unfold word. now rewrite A.
Qed.
Lemma seen d st b i:observed d st -> (i<8)%nat ->
 Z.testbit (word st (id (bus b))) (Z.of_nat i)=flag st (key b i).
Proof.
 intros H I. rewrite (value_at d _ b H),<-Reclaim.extract by lia.
 assert (F:field (pack b) (Z.of_nat i) 1=Some (Some (tap b i))) by
  (destruct b;do 8 (destruct i;[reflexivity|]);lia).
 pose proof (slice _ _ _ (Z.of_nat i) 1 _ H (proj1 (wires b)) ltac:(exact (Nat2Z.is_nonneg i)) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=8);lia) F) as X.
 unfold StqWrite.cut in X. now rewrite X.
Qed.
Theorem granted d st i : observed d st -> (i<8)%nat ->
 flag st (id (ResetOffers.lp (CsrPathFreeOffer.item i)))=true ->
 flag st (req i)=true -> flag st (CsrPathFreeValid.valid i)=true.
Proof.
 intros H I P X. change (flag st (key true i)=true). rewrite <- (seen _ _ true _ H I).
 apply (CsrPathFreeBlock.valid _ _ H _ I P). change (Z.testbit (word st (id (bus false))) (Z.of_nat i)=true). rewrite (seen _ _ false _ H I). exact X.
Qed.
End CsrPathFreeBits.
