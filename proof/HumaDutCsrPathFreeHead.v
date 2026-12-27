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
From Huma Require Import HumaDutCsrPathFreeSum HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex HumaDutStateNextPoolHistory HumaDutStateNextSeed HumaDutCsrPathFreeZero.
Module CsrPathFreeHead.
Import CsrPathFreeFire StateNextWindow StateNextDepth.
Definition branch st := bitSlice (word st 219842) 231 238.
Definition advance st:=
 if flag st 89879 then word st 218442 else
 if flag st 236994 then branch st else (head st+RobTally.tally (used st) 8) mod 128.
Lemma step init env s j :
 DutTrace.legal init env s (S j) ->
 head (fst(s(S j)))=if ExDivTrace.rst env j then advance (fst(s j)) else 0.
Proof.
 intro L. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (DutInput.at_edge _ _ _ _ P) as [d [H [I B]]].
 set (st:=fst(s j)) in *.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [c [G R]].
 pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as A.
 pose proof (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto)) as Q.
 pose (m:=Tap 219842 238 (Some 231) 268 218).
 pose proof (good_tap d st H 7 m ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as V.
 pose proof (LoadLogic.mux d st H 278784 577 230 7 236994 (tap_expr 7 m) (node 218444) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) Q V (PhysicalPc.get _ _ H 218444 7 575 21 ltac:(vm_compute;auto))) as Y.
 assert (E:row_at inputs 2 166=Some (RV.Eqn 367039 7 false None (RV.resize 7 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (B _ _ _ E) as [z [Z T]].
 assert (O:good d st 7 (node 367039) z) by exact (conj Z (eq_trans (I _ _ _ E) T)).
 pose proof (LoadLogic.mux d st H 278785 579 644 7 89879 (node 367039) (node 278784) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) A O Y) as W.
 pose proof (LoadLogic.mux d st H 278786 584 900 7 89879 (node 218442) (node 278785) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) A (PhysicalPc.get _ _ H 218442 7 348 266 ltac:(vm_compute;auto)) W) as X.
 pose proof (MatchFtqBus.same _ _ _ _ _ X) as D.
 pose proof (MatchDecodeBus.mask c st 278782 586 164 7 (node 278786) _ _ G R
  ltac:(vm_compute;reflexivity) ltac:(lia) (PhysicalPc.get _ _ G 278786 7 584 900 ltac:(vm_compute;auto))) as L0. fold st in L0.
 unfold head at 1. rewrite (RobCursor.capture e _ _ 256171 7 278782 863 89 586 164 J U
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),L0,D.
 unfold advance. rewrite (CsrPathFreeSum.advanced _ _ H).
 destruct (flag st 89879);reflexivity.
Qed.
End CsrPathFreeHead.
