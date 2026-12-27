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
From Huma Require Import HumaDutStqArray HumaDutGprPermitPins.
From Huma Require Import HumaDutExLoadMaskCore HumaDutStqFastTypeScFirst HumaDutStqFastTypeScShift HumaDutStqFastTypeScGrant HumaDutSqCursor HumaDutStqArray.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutExLoadBits.
Module NpcDeepLdMmio.
Import WbRobMask GprPermitFast.
Definition whole (l:link) := Tap (id l) 1 None (ReadZero.page l) (idx l).
Definition bank := (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 155489 358 121)))
 (ArbBus.Wire 1 (whole (L 155034 358 120))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 154628 358 119)))
 (ArbBus.Wire 1 (whole (L 154229 358 118)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153820 358 117)))
 (ArbBus.Wire 1 (whole (L 153419 358 116))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 153018 358 115)))
 (ArbBus.Wire 1 (whole (L 152622 358 114))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 152210 358 113)))
 (ArbBus.Wire 1 (whole (L 151775 358 112))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 151352 358 111)))
 (ArbBus.Wire 1 (whole (L 150965 358 110)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 150567 358 109)))
 (ArbBus.Wire 1 (whole (L 150181 358 108))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 149775 358 107)))
 (ArbBus.Wire 1 (whole (L 149338 358 106)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148905 358 105)))
 (ArbBus.Wire 1 (whole (L 148523 358 104))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 148124 358 103)))
 (ArbBus.Wire 1 (whole (L 147739 358 102)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 147339 358 101)))
 (ArbBus.Wire 1 (whole (L 146904 358 100))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 146467 358 99)))
 (ArbBus.Wire 1 (whole (L 146081 358 98))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 145680 358 97)))
 (ArbBus.Wire 1 (whole (L 145302 358 96))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144896 358 95)))
 (ArbBus.Wire 1 (whole (L 144462 358 94)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 144026 358 93)))
 (ArbBus.Wire 1 (whole (L 143638 358 92))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 143237 358 91)))
 (ArbBus.Wire 1 (whole (L 142850 358 90))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 142457 358 89)))
 (ArbBus.Wire 1 (whole (L 142028 358 88))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 141590 358 87)))
 (ArbBus.Wire 1 (whole (L 141189 358 86)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 140795 358 85)))
 (ArbBus.Wire 1 (whole (L 140399 358 84))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 140004 358 83)))
 (ArbBus.Wire 1 (whole (L 139590 358 82))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 139156 358 81)))
 (ArbBus.Wire 1 (whole (L 138738 358 80))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 138349 358 79)))
 (ArbBus.Wire 1 (whole (L 137950 358 78)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 137564 358 77)))
 (ArbBus.Wire 1 (whole (L 137156 358 76))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 136720 358 75)))
 (ArbBus.Wire 1 (whole (L 136288 358 74)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135907 358 73)))
 (ArbBus.Wire 1 (whole (L 135507 358 72))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 135120 358 71)))
 (ArbBus.Wire 1 (whole (L 134721 358 70)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 134285 358 69)))
 (ArbBus.Wire 1 (whole (L 133849 358 68))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 133463 358 67)))
 (ArbBus.Wire 1 (whole (L 133065 358 66))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 132687 358 65)))
 (ArbBus.Wire 1 (whole (L 132311 358 64))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131894 358 63)))
 (ArbBus.Wire 1 (whole (L 131492 358 62)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (L 131093 358 61)))
 (ArbBus.Wire 1 (whole (L 130679 358 60))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (L 130265 358 59)))
 (ArbBus.Wire 1 (whole (L 129850 358 58)))))))))
.
Lemma width : ArbBus.width bank=64.
Proof. reflexivity. Qed.
Lemma valid : ArbBus.valid bank.
Proof.
 apply (NpcBankCheck.bus_ok (map (fun n=>Nat.eqb n 358) (seq 0 359))).
 vm_compute;reflexivity.
Qed.
Lemma selected d st q l :
 observed d st -> 0<=q<64 -> ArbBus.field bank q 1=Some (Some (whole l)) ->
 flag st (id l)=false -> Z.testbit (word st 129069) q=false.
Proof.
 intros H Q F A. pose proof (ArbBus.evaluate d st _ H valid) as T.
 rewrite width in T.
 pose proof (ArbBus.slice _ _ _ q 1 _ H valid (proj1 Q) ltac:(lia) ltac:(rewrite width;lia) F) as X.
 assert (P:Z.testbit (ArbBus.val st bank) q=false).
 { rewrite <-Reclaim.extract by lia. unfold StqWrite.cut in X. rewrite X. exact A. }
 exact (proj2 (NpcDeepLdCuts.mask d st H q Q (L 129069 383 730) (ArbBus.expr bank)
  (L 129068 381 564) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (ex_intro _ _ (conj T P)))).
Qed.
End NpcDeepLdMmio.
