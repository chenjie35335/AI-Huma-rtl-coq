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
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
Module CsrPathFreeSum.
Import CsrPathFreeFire StateNextWindow.
Definition partial i:=match i with O=>RV.lit 4 0 | S k=>node (213499+Z.of_nat k) end.
Definition sum i:=nth i [L 213499 537 144;L 213500 539 387;L 213501 540 507;L 213502 543 813;
  L 213503 564 811;L 213504 568 209;L 213505 570 326;L 213506 573 101] StateNextGrant.none.
Definition carry i:=join 4 1 (RV.lit 3 0) (node (fire i)).
Lemma cells_ok i:(i<8)%nat ->
 partial (S i)=op (sum i) /\ drives (sum i) 4 (VExprBinOp VBinAdd (partial i) (carry i)).
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma count i:(i<=8)%nat -> good d st 4 (partial i) (RobTally.tally (used st) i).
Proof.
 induction i as [|i IH];intro I;[split;[cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 destruct (cells_ok _ I) as [E D].
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ (proj2 (proj2 (proj2 (CsrPathFreeFire.wires _ I)))))) as U.
 pose proof (StateNextPushRank.widen d st 3 1 _ _ ltac:(lia) ltac:(lia)
   (CsrPathFreeOffer.as_good _ _ _ _ U)) as V.
 change (ev d st (carry i)=value 4 (Z.b2z (used st i))) in V.
 assert (K:0<=RobTally.tally (used st) (S i)<2^4) by (pose proof (RobTally.range (used st) (S i));lia).
 rewrite E. split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact K|]. unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 set (x:=RobTally.tally (used st) i) in *. set (y:=Z.b2z (used st i)).
 assert (Y:0<=y<2^4) by (unfold y;destruct (used st i);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (x+y)).
 now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma advanced: word st 218444=(head st+RobTally.tally (used st) 8) mod 128.
Proof.
 pose proof (count 8 ltac:(lia)) as G.
 pose proof (StateNextPushRank.widen d st 3 4 _ _ ltac:(lia) ltac:(lia) G) as V.
 destruct (PhysicalPc.get d st H 256171 7 863 89 ltac:(vm_compute;auto)) as [X A].
 change (ev d st (node 256171)=value 7 (word st 256171)) in A.
 change (0<=word st 256171<128) in X.
 assert (T:drives (L 218444 575 21) 7 (VExprBinOp VBinAdd (node 256171) (join 7 4 (RV.lit 3 0) (partial 8))))
  by (vm_compute;reflexivity).
 assert (Y:0<=RobTally.tally (used st) 8<128) by (destruct G;lia).
 assert (R:rd d st 218444=value 7 ((head st+RobTally.tally (used st) 8) mod 128)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V,A. change (3+4) with 7 in V. rewrite A,V.
   change (value 7 (Z.land (((word st 256171 mod 128+RobTally.tally (used st) 8 mod 128) mod 128) mod 128) (Z.ones 7))=value 7 ((head st+RobTally.tally (used st) 8) mod 128)).
   rewrite Z.land_ones by lia. change (2^7) with 128. rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity. }
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ T)).
 unfold word at 1. rewrite R. reflexivity.
Qed.
End Circuit.
End CsrPathFreeSum.
