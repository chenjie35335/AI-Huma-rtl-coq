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

Module StateNextFresh.
Import MatchPipe MatchExtract MatchTree.
Record pins := Pins { dst:link; fp:link; origin:link; move:link; alias_key:link; free:link }.
Definition ports := [
 Pins (L 182957 507 136) (L 256306 863 224) (L 177763 504 849) (L 170326 385 155) (L 204078 268 350) (L 175640 504 452);
 Pins (L 182976 507 155) (L 256335 863 253) (L 178421 504 850) (L 170823 385 156) (L 204177 268 352) (L 175804 504 453);
 Pins (L 182989 507 171) (L 256364 863 282) (L 179045 504 851) (L 171430 385 157) (L 204277 268 354) (L 175969 504 454);
 Pins (L 183009 507 184) (L 256393 863 311) (L 179714 504 852) (L 171944 385 158) (L 204384 268 356) (L 176135 504 455);
 Pins (L 183038 507 194) (L 256422 863 340) (L 180420 504 853) (L 172506 385 159) (L 204489 268 358) (L 176299 504 456);
 Pins (L 183063 507 201) (L 256451 863 369) (L 181159 504 854) (L 173158 385 160) (L 204593 268 360) (L 176464 504 457);
 Pins (L 183093 507 205) (L 256480 863 398) (L 181909 504 855) (L 173814 385 161) (L 204694 268 362) (L 176631 504 458);
 Pins (L 183113 507 207) (L 256509 863 427) (L 182712 504 857) (L 174896 385 162) (L 204798 268 364) (L 176795 504 460)].
Definition port i := nth i ports (hd (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) ports).
Definition valid p :=
  atwidth (fp p) 1 /\ atwidth (move p) 1 /\ atwidth (alias_key p) 7 /\ atwidth (free p) 7 /\
  drives (origin p) 7 (VExprCond (op (move p)) (op (alias_key p)) (op (free p))) /\
  drives (dst p) 7 (VExprCond (op (fp p)) (RV.lit 7 0) (op (origin p))).
Definition fields i :=
  let s := MatchRename.port i in let p:=port i in
  seek (fresh s) 161 7 = Some (id (dst p),0) /\
  seek (fresh s) 132 1 = Some (id (move p),0) /\
  seek (stale s) 161 7 = Some (key (MatchDispatch.f4 (MatchDecodeBus.row i)),0) /\
  seek (stale s) 132 1 = Some (key (MatchDispatch.f6 (MatchDecodeBus.row i)),0).
Lemma checked : Forall valid ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma wired i : (i<8)%nat -> fields i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
End StateNextFresh.
