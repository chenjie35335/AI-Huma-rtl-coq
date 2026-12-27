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
From Huma Require Import HumaDutMoveTree HumaDutMoveLookup HumaDutMoveCert0 HumaDutMoveCert1 HumaDutMoveCert2 HumaDutMoveCert3 HumaDutMoveCert4 HumaDutMoveCert5 HumaDutMoveCert6 HumaDutMoveCert7.
Module MoveSample.
Import StateNextMuxTree MoveTree.
Lemma complete i:(i<8)%nat -> exists tr,cert i tr.
Proof.
 intro I.
 destruct i as [|i];[exists move_tree0;exact move_wired0|].
 destruct i as [|i];[exists move_tree1;exact move_wired1|].
 destruct i as [|i];[exists move_tree2;exact move_wired2|].
 destruct i as [|i];[exists move_tree3;exact move_wired3|].
 destruct i as [|i];[exists move_tree4;exact move_wired4|].
 destruct i as [|i];[exists move_tree5;exact move_wired5|].
 destruct i as [|i];[exists move_tree6;exact move_wired6|].
 destruct i as [|i];[exists move_tree7;exact move_wired7|]. lia.
Qed.
Definition pin l w:=Tap (id l) w None (ReadZero.page l) (idx l).
Definition mapbit r:=Tap 281034 231 (Some (7*r)) 621 1006.
Definition keybit i:=Tap 330486 1424 (Some (1380-178*Z.of_nat i)) 778 614.
Definition map_at st r:=pick st 7 (mapbit r).
Definition key_at st i:=pick st 6 (keybit i).
Lemma mapff n:(n<33)%nat ->
 Capture.ff 7 (pin (slot n) 7) (mapbit (Z.of_nat n)).
Proof. intro B. do 33 (destruct n;[vm_compute;repeat split;discriminate|]);lia. Qed.
Lemma addrff i:(i<8)%nat -> Capture.ff 6 (pin (addr i) 6) (keybit i).
Proof. intro B. do 8 (destruct i;[vm_compute;repeat split;discriminate|]);lia. Qed.
Theorem lookup start env s p i :
 DutTrace.legal start env s (S p) -> (i<8)%nat ->
 let st:=fst (s p) in let next:=fst (s (S p)) in
 let r:=key_at st i in 0<=r<33 -> StateNextInput.bypass next i=map_at st r.
Proof.
 intros L I st next r B.
 destruct (complete _ I) as [tr [Root [Width [Ids Wire]]]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [F U]].
 pose proof (MoveLookup.run d next H i (PhysicalPc.get d next H _ _ _ _ Width) tr Wire) as T.
 pose proof (Capture.capture _ _ _ F U _ _ _ (addrff _ I)) as A.
 change (word next (id (addr i))=r) in A.
 rewrite A,Ids in T.
 assert (Hit:existsb (fun n=>r =? Z.of_nat n) (seq 0 33)=true).
 { apply existsb_exists. exists (Z.to_nat r). split;[apply in_seq;lia|apply Z.eqb_eq;lia]. }
 rewrite Hit in T.
 unfold StateNextInput.bypass. rewrite <-Root,(MatchFtqBus.same _ _ _ _ _ T).
 pose proof (Capture.capture _ _ _ F U _ _ _ (mapff (Z.to_nat r) ltac:(lia))) as M.
 rewrite Z2Nat.id in M by lia. exact M.
Qed.
End MoveSample.
