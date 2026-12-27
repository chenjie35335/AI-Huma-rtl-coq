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
Module StqFastTypeQIdLayout.
Import StqUpdate.
Definition wires_at i:=nth i [(Pin 279157 502 121);(Pin 279074 502 120);(Pin 278847 502 119);(Pin 278774 502 118);(Pin 278705 502 117);(Pin 278592 502 116);(Pin 277785 502 115);(Pin 277703 502 114);(Pin 277620 502 113);(Pin 277540 502 112);(Pin 277440 502 111);(Pin 277355 502 110);(Pin 277265 502 109);(Pin 277183 502 108);(Pin 277105 502 107);(Pin 277032 502 106);(Pin 276925 502 105);(Pin 276854 502 104);(Pin 276775 502 103);(Pin 276699 502 102);(Pin 276608 502 101);(Pin 276417 502 100);(Pin 276247 502 99);(Pin 276111 502 98);(Pin 276043 502 97);(Pin 275975 502 96);(Pin 275908 502 95);(Pin 275836 502 94);(Pin 275763 502 93);(Pin 275690 502 92);(Pin 275615 502 91);(Pin 275540 502 90);(Pin 275464 502 89);(Pin 275391 502 88);(Pin 275314 502 87);(Pin 275244 502 86);(Pin 275167 502 85);(Pin 275090 502 84);(Pin 275019 502 83);(Pin 274943 502 82);(Pin 274869 502 81);(Pin 274794 502 80);(Pin 274719 502 79);(Pin 274648 502 78);(Pin 274575 502 77);(Pin 274501 502 76);(Pin 274428 502 75);(Pin 274356 502 74);(Pin 274283 502 73);(Pin 274209 502 72);(Pin 274135 502 71);(Pin 274060 502 70);(Pin 273980 502 69);(Pin 273904 502 68);(Pin 273828 502 67);(Pin 273750 502 66);(Pin 273675 502 65);(Pin 273584 502 64);(Pin 273505 502 63);(Pin 360230 502 62);(Pin 360158 502 125);(Pin 360086 502 124);(Pin 360011 502 123);(Pin 359923 502 122)] (Pin 0 0 0).
Definition tagpin q:=wires_at (Z.to_nat q).
Definition payload q:=fresh (port_at q).
Definition update_tag q:=VExprCond (ref (alloc (port_at q))) (slice (payload q) 44 35 8)
  (join 8 1 (ref (old q 15)) (ref (old q 14))).
Definition layout (f:WbRobMask.lookup_fn) q:=
 let a:=old q 15 in
 id a=StqArray.base q+15 /\ member f a 7 /\ member f (old q 14) 1 /\ member f (tagpin q) 8 /\
 route_eq f (tagpin q) 8 (update_tag q) /\
 f (pg a) (ix a)=Some (RV.Eqn (id a) 7 true None (RV.resize 7 (slice (tagpin q) 8 1 7))).
Definition verify f ns:=fold_right (fun n P=>layout f (Z.of_nat n) /\ P) True ns.
Local Notation memo:=(WbRobMask.cache [502;856;857]%nat).
Lemma checked : verify memo (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma check q : 0<=q<64 -> layout (row_at cells) q.
Proof.
 intro Q. assert (R:forall ns,verify memo ns -> In (Z.to_nat q) ns -> layout memo q).
 { induction ns as [|n ns IH];intros M N;[contradiction|].
   destruct M as [A B]. destruct N as [->|N];[now rewrite Z2Nat.id in A by lia|exact (IH B N)]. }
 pose proof (R _ checked ltac:(apply in_seq;lia)) as C. unfold layout,member,route_eq in C.
 repeat rewrite WbRobMask.cache_ok in C. exact C.
Qed.
End StqFastTypeQIdLayout.
