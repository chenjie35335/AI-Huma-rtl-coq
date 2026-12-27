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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
Module PipelineStoreGenerationFf.
Import StqUpdate StqFastTypeQIdLayout.
Definition layout14 (f:WbRobMask.lookup_fn) q:=
 let a:=old q 14 in id a=StqArray.base q+14 /\
 f (pg a) (ix a)=Some (RV.Eqn (id a) 1 true None (RV.resize 1 (slice (tagpin q) 8 0 1))).
Definition verify14 f ns:=fold_right (fun n P=>layout14 f (Z.of_nat n) /\ P) True ns.
Local Notation memo14:=(WbRobMask.cache [856;857]%nat).
Lemma checked14 : verify14 memo14 (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma check14 q : 0<=q<64 -> layout14 (row_at cells) q.
Proof.
 intro Q. assert (R:forall ns,verify14 memo14 ns -> In (Z.to_nat q) ns -> layout14 memo14 q).
 { induction ns as [|n ns IH];intros M N;[contradiction|].
   destruct M as [A B]. destruct N as [->|N];[now rewrite Z2Nat.id in A by lia|exact (IH B N)]. }
 pose proof (R _ checked14 ltac:(apply in_seq;lia)) as C. unfold layout14 in C.
 rewrite WbRobMask.cache_ok in C. exact C.
Qed.
Definition incoming st q:=grab st (payload q) 35 1.
Definition stored st q:=StqTrace.ff st q 14 1.
Theorem capture start env s j q :
 DutTrace.legal start env s (S j) -> 0<=q<64 ->
 let st:=fst (s j) in let after:=fst (s (S j)) in
 stored after q=(if SqNextControl.fresh st q then incoming st q else stored st q).
Proof.
 intros L Q st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (check _ Q) as (_&O&B&T&D&_). destruct (check14 _ Q) as [J A]. destruct (StqUpdate.valid _ Q) as (V&F&_).
 pose proof (fragment _ _ H (payload q) 44 35 8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as Y.
 pose proof (full _ _ H (old q 15) 7 ltac:(lia) O) as M.
 pose proof (full _ _ H (old q 14) 1 ltac:(lia) B) as N.
 pose proof (LoadAddress.combine _ _ 7 1 _ _ _ _ ltac:(lia) ltac:(lia) M N) as Z0.
 pose proof (Stq.result _ _ H _ _ _ _ D (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
   (flagbit _ _ H _ V) Y Z0))) as E.
 destruct (fragment _ _ H _ 8 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T) as [G P].
 pose proof (resize_same d st 1 _ _ ltac:(lia) G P) as R.
 pose proof (U _ _ _ A eq_refl eq_refl _ R) as W. cbn [RV.lhs] in W.
 unfold stored,StqTrace.ff. rewrite <-J. unfold word at 1. fold st after in W. rewrite W. fold st in E.
 unfold grab at 1. rewrite E. unfold SqNextControl.fresh. destruct (flag_of st (alloc (port_at q))).
 - unfold incoming,grab.
   change (MatchExtract.cut (bitSlice (word st (id (payload q))) 35 (35+8)) 0 1 mod 2^1=cut (word st (id (payload q))) 35 1).
   rewrite (MatchExtract.nested (word st (id (payload q))) 35 8 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
   unfold MatchExtract.cut,cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.mod_mod by lia. reflexivity.
 - rewrite cut_split by lia. change (cut (word st (id (old q 14))) 0 1 mod 2^1=word st (id (old q 14)) mod 2^1).
   rewrite cut_zero,Z.mod_mod by lia. reflexivity.
Qed.
End PipelineStoreGenerationFf.
