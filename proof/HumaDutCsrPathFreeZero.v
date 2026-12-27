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
Module CsrPathFreeZero.
Import CsrPathFreeTag StateNextPoolHistory StateNextRetiredTag StateNextWindow StateNextReusedTag.
(* Last reset before an unwritten hole, or a retiring instruction whose
   own reference count and all earlier changes permit freeing tag zero. *)
Definition hole env (s:nat->IFF) p a:=
  95<=a /\ exists k,(k<p)%nat /\ ExDivTrace.rst env k=false /\ kept env s a k p.
Definition returned env (s:nat->IFF) p a:=
 exists k i,(k<p)%nat /\ kept env s a k p /\ ExDivTrace.rst env k=true /\
 let st:=fst(s k) in
 (i<8)%nat /\ StateNextPushRank.position st i=a /\ StateNextPushPayload.released st i=0 /\
 Reclaim.enabled st i=true /\
 StateNextCounterPort.count st 0+changes st true 0 (S i)=changes st false 0 (S i).
Theorem zero_cell start env s p a :
 DutTrace.legal start env s p -> (0<p)%nat -> 0<=a<128 ->
 (StateNextArray.data (fst(s p)) a=0 <-> hole env s p a \/ returned env s p a).
Proof.
 intros L P A. split.
 - intro X. destruct (latest _ _ _ _ _ _ L P A X) as (k&K&[[R V]|W]&Q).
   + left. split;[destruct (a<?95) eqn:B;[lia|apply Z.ltb_ge in B;lia]|exists k;auto].
   + right. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as U.
     destruct (proj1 (StateNextPushEvent.write_iff _ _ _ _ _ _ U A) W) as (R&i&I&T&M&Z).
     pose proof (proj1 (StateNextReusedTag.on_trace _ _ _ _ i U I) T) as G.
     rewrite Z in G. exists k,i. exact (conj K (conj Q (conj R (conj I (conj M (conj Z G)))))).
 - intros [[B [k [K [R Q]]]]|(k&i&K&Q&R&I&M&Z&Y)].
   + apply (replay _ _ _ _ _ _ k L A). refine (conj K (conj (or_introl (conj R _)) Q)).
     now rewrite (proj2 (Z.ltb_ge _ _) B).
   + apply (replay _ _ _ _ _ _ k L A). refine (conj K (conj (or_intror _) Q)).
     pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as U.
     apply (proj2 (StateNextPushEvent.write_iff _ _ _ _ _ _ U A)).
     refine (conj R (ex_intro _ i (conj I (conj _ (conj M Z))))).
     apply (proj2 (StateNextReusedTag.on_trace _ _ _ _ i U I)). rewrite Z. exact Y.
Qed.
Definition risk env (s:nat->IFF) p i :=
 let st:=fst(s p) in
 exists h,(h<8)%nat /\ pick st i h=true /\ Z.of_nat h<StateNextDepth.depth st<128 /\
 let a:=address st h in hole env s p a \/ returned env s p a.
Theorem exact_zero init env s p i :
 DutTrace.legal init env s p -> (0<p)%nat -> (i<8)%nat ->
 flag (fst(s p)) (CsrPathFreeValid.valid i)=true ->
 (StateNextInput.alloc (fst(s p)) i=0 <-> risk env s p i).
Proof.
 intros L P I V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split.
 - intro Z. destruct (CsrPathFreeValid.granted _ _ _ H I V) as [h [J Y]].
   destruct (CsrPathFreeTag.selected _ _ H _ _ I J Y) as [B X].
   exists h. refine (conj J (conj Y (conj B _))).
   apply (proj1 (zero_cell _ _ _ _ _ L P (Z.mod_pos_bound _ 128 ltac:(lia)))). exact (eq_trans (eq_sym X) Z).
 - intros (h&J&Y&_&A). rewrite (proj2 (CsrPathFreeTag.selected _ _ H _ _ I J Y)).
   apply (proj2 (zero_cell _ _ _ _ _ L P (Z.mod_pos_bound _ 128 ltac:(lia)))). exact A.
Qed.
End CsrPathFreeZero.
