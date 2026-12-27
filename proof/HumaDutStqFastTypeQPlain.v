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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQAddress HumaDutStqFastTypeQIssue HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoPermit HumaDutStqFastTypeAmoLife HumaDutStqFastTypeAmoHistory HumaDutStqFastTypeAmoEdge HumaDutRobDoneEnqueue HumaDutStqFastTypeQLife HumaDutStqFastTypeStore HumaDutStqFastTypeNormal HumaDutLdEnable.
Module StqFastTypeQPlain.
Import StqFastTypeQOrigin StqFastTypeQLink StqFastTypeAmoPermit StqFastTypeQIssue.
Lemma cause start env s j q t i :
 DutTrace.legal start env s j -> (i<8)%nat -> origin env s j q t i ->
 let st:=fst (s (S t)) in
 (S t<j)%nat /\ RobEnqueue.active st i /\ StqFastTypeQRank.req st i=true /\
 (kind st i=6 \/ kind st i=18) /\ lane st i=index st i /\ SqNextControl.fresh st (lane st i)=true.
Proof.
 intros L I (k&p&K&_&_&m&M&_&_&_&n&N&_&[B _]&D) st.
 split;[lia|]. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 exact (issue d st n i H I D).
Qed.
(* This ISA condition concerns only actual store-queue allocations, including
   speculative ones. It does not constrain unselected instruction words. *)
Definition no_atomic (s:nat->IFF) j :=
 forall a i,(0<a<j)%nat -> let st:=fst (s a) in
 RobEnqueue.active st i -> StqFastTypeQRank.req st i=true -> kind st i<>18.
Lemma linked_plain start env s j q x :
 DutTrace.legal start env s j -> no_atomic s j ->
 StqProtocol.stores (LoadHistory.key x)=true -> linked env s j q x.
Proof.
 intros L A S0 t i I U. destruct (cause _ _ _ _ _ _ _ L I U) as (B & P & R & [K|K] & _).
 - rewrite (StqFastTypeStore.store_opcode _ S0). exact (opcode _ _ _ t i (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) I K).
 - exfalso. exact (A (S t) i ltac:(lia) P R K).
Qed.
Theorem stores start env s j i x :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> fst (SqNextReplay.selected s j i)=6 ->
 StqProtocol.stores (LoadHistory.key x)=true -> SqNextPermit.owned s j i ->
 no_atomic s j -> SqNextPermit.contract s j i.
Proof.
 intros L E R K S0 W B. exact (StqFastTypeQLife.stores _ _ _ _ _ x L E R K S0 W
   (linked_plain _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B S0)).
Qed.
Theorem ordinary start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 RobHistory.redirects env s j -> LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true -> SqNextPermit.owned s j i ->
 no_atomic s j -> SqNextPermit.contract s j i.
Proof.
 intros L E R T S0 W B. exact (StqFastTypeQLife.ordinary _ _ _ _ _ L E R T S0 W
   (linked_plain _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B S0)).
Qed.
End StqFastTypeQPlain.
