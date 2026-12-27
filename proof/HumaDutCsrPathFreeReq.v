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
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
Module CsrPathFreeReq.
Import CsrPathFreeBits CsrPathFreeOffer CsrPathFreeOrigin StateNextFresh.
Definition pair i:=nth i [168019;168262;168354;168476;168719;168877;169036;169198] 0.
Definition int_req i:=nth i [168023;168266;168365;168493;168725;168883;169043;169204] 0.
Definition fresh i:=nth i [168073;168271;168381;168573;168753;168912;169070;169230] 0.
Definition not_fp i:=nth i [L 169262 2 328;L 169277 2 540;L 169291 2 758;L 169307 2 982;
  L 169322 2 1212;L 169337 3 48;L 169355 3 290;L 169220 3 538] StateNextGrant.none.
Definition inv x:=VExprUniOp VUniNeg (RV.resize 1 (node x)).
Definition band a b:RV.expr:=VExprBinOp VBinBAnd a b.
Lemma network i : (i<8)%nat -> let p:=port i in
 located 863 (223+29*i) (GprPermitFlow.dec i) 1 /\
 drives (L (pair i) 15 (72+i)) 1 (band (ResetRename.sel 256533 (Z.of_nat i)) (node (GprPermitFlow.dec i))) /\
 drives (not_fp i) 1 (inv (id (fp p))) /\
 drives (L (int_req i) 64 (12+i)) 1 (band (node (pair i)) (op (not_fp i))) /\
 drives (L (fresh i) 387 (480+i)) 1 (inv (id (move p))) /\
 drives (L (req i) 390 (19+i)) 1 (band (node (int_req i)) (node (fresh i))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma invert d st a b : observed d st -> drives a 1 (inv (id b)) -> atwidth b 1 ->
 flag st (id b)=false -> PhysicalGuard.read d st (id a) true.
Proof.
 intros H T W F. pose proof (tap_bit _ _ H _ _ _ W) as B. rewrite F in B.
 apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,inv,RV.resize,RV.cast,node.
 cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity.
Qed.
Lemma issued d st i : observed d st -> (i<8)%nat ->
 active st i=true -> request st i -> flag st (req i)=true.
Proof.
 intros H I A [P [F M]].
 destruct (network _ I) as (T&E&U&J&V&K).
 destruct (StateNextInput.ports_ok _ I) as [X [Y _]].
 pose proof (invert _ _ _ _ H U X F) as Z.
 pose proof (invert _ _ _ _ H V Y M) as Q.
 assert (W:flag st (GprPermitFlow.dec i)=true).
 { change (StqWrite.cut (word st (GprPermitFlow.dec i)) 0 1=1) in P.
   rewrite StqWrite.cut_zero,Z.mod_small in P by (try lia;exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ T))).
   exact (proj2 (Z.eqb_eq _ _) P). }
 pose proof (index _ _ _ H I) as B. rewrite A in B.
 pose proof (tap_bit _ _ H _ _ _ T) as D. rewrite W in D.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true E B D) as L.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true J L Z) as N.
 exact (ReadRoute.bit_value _ _ _ true (TrapLogic.band _ _ H _ _ _ _ _ true true K N Q)).
Qed.
Lemma activated init env s t i p :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) i ->
 window env s t i p -> flag (fst(s p)) (CsrPathFreeValid.valid i)=true.
Proof.
 intros L [I A] W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) as D.
 clear H A d. induction t as [|t IH];destruct W as (T&P&R&X&Y);[lia|].
 pose proof (step _ _ _ _ _ L I D) as Z. cbv zeta in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as G.
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R in Z. destruct (Frame.at_edge _ _ _ _ G) as [d H].
   exact (granted _ _ _ H I (proj2 Z) (issued _ _ _ H I (proj1 Z) X)).
 - rewrite (proj2 (Y (S t) ltac:(lia))) in Z.
   apply (IH G);[|exact Z]. split;[lia|]. refine (conj P (conj R (conj X _))).
   intros q J. apply Y;lia.
Qed.
End CsrPathFreeReq.
