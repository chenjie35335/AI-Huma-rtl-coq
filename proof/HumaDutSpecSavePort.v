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
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveLow.
Import SpecSaveLow.
Module SpecSavePort.
Lemma off start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 word (fst (s (S j))) (id (atn reqs i))=0.
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (Forall_inv spec_cert0) as P.
 set (x:=hd (Path 0 0 [] [] (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) (ReadZero.L 0 0 0) [] [] (ReadZero.L 0 0 0)) spec_rows0).
 assert (C:SpecMap.checked x) by exact (proj2 (proj2 (proj2 P))).
 pose proof (SpecChoose.request_bit _ _ H x i C I) as V.
 change (ev d (fst (s (S j))) (op (atn reqs i))=value 1 (Z.b2z (SpecMap.hit (fst (s (S j))) 0 i))) in V.
 rewrite (SpecZero.no_hit _ _ _ _ _ L I) in V.
 apply (MatchFtqBus.same d _ _ 1). split;[lia|exact V].
Qed.
Lemma port start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 word (fst (s (S j))) 256567=0 -> word (fst (s (S j))) (id (low i))=0.
Proof.
 intros L I A. set (st:=fst (s (S j))) in *.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (wires _ I) as (W&O&U&D&T&M).
 destruct (evaluate _ _ _ H W) as [_ E].
 rewrite U,(clear st _ W O (fun k B=>off _ _ _ _ k L B)) in E.
 assert (F:PhysicalGuard.read d st (id (atn gates i)) false).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast in *.
   cbn [evalExpr sfbits]. rewrite E. reflexivity. }
 assert (R:atwidth (ReadZero.L 256567 863%nat 485%nat) 7) by (vm_compute;auto).
 pose proof (PhysicalPc.get d st H _ _ _ _ R) as B.
 change (good d st 7 (node 256567) (word st 256567)) in B. rewrite A in B.
 apply (MatchFtqBus.same d _ _ 7).
 exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ _ M ltac:(lia) F (PhysicalPc.get d st H _ _ _ _ T) B).
Qed.
End SpecSavePort.
