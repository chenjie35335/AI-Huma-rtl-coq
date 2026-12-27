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
From Huma Require Import HumaDutCsrPathFreeTag HumaDutCsrPathFreeValid HumaDutStateNextRetiredTag HumaDutStateNextReusedTag HumaDutStateNextPoolHistory HumaDutStateNextPushEvent HumaDutStateNextPushPayload HumaDutStateNextPushIndex HumaDutStateNextPushRank HumaDutStateNextCounterPort HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathFreeRetire HumaDutCsrPathFreeZero HumaDutCsrPathFreeOrigin HumaDutCsrPathFreeHole HumaDutWbRobNonzero.
Module CsrPathFreeGuard.
Import CsrPathFreeHole StateNextWindow StateNextPoolHistory.
Definition guards env s k n :=
 forall t m, WbRobNonzero.allocated_lane s k n t m ->
 forall p, CsrPathFreeOrigin.window env s t m p ->
 forall h,(h<8)%nat -> CsrPathFreeTag.pick (fst(s p)) m h=true ->
 let a:=address (fst(s p)) h in
 (forall q j,(q<j<p)%nat -> ExDivTrace.rst env q=false -> kept env s a q p -> ~crossed (fst(s j))) /\
 ~StateNextRetiredTag.released_from env s p a 0.
Theorem safe init env s k n :
 DutTrace.legal init env s k -> guards env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L G t m Alloc p Window (h&H&Y&D&X).
 destruct (G _ _ Alloc _ Window _ H Y) as [C N].
 pose proof (proj1 Window) as B. pose proof (proj1 (proj1 Alloc)) as T.
 pose proof (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) as LP.
 destruct X as [X|(q&i&K&Q&R&I&M&Z&W)].
 - exact (excluded _ _ _ _ h LP (proj1 D) C X).
 - set (a:=address (fst(s p)) h) in *.
   assert (A:0<=a<128) by (apply Z.mod_pos_bound;lia).
   pose proof (WbRobRetained.prefix _ _ _ _ q LP ltac:(lia)) as U.
   assert (Write: write_back env s a 0 q).
   { apply (proj2 (StateNextPushEvent.write_iff _ _ _ _ _ _ U A)).
     refine (conj R (ex_intro _ i (conj I (conj _ (conj M Z))))).
     apply (proj2 (StateNextReusedTag.on_trace _ _ _ _ i U I)). rewrite Z. exact W. }
   assert (Last:last env s a 0 p q) by exact (conj K (conj (or_intror Write) Q)).
   destruct (StateNextRetiredTag.retired _ _ _ _ a 0 q LP (proj1 (proj2 Window)) A Last Write) as [l Phys].
   apply N. exists q,l. exact (conj Last Phys).
Qed.
End CsrPathFreeGuard.
