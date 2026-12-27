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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutArbGate HumaDutExMulMask.
From Huma Require Import HumaDutGprIqMask HumaDutGprOpIqPacket HumaDutGprOpIqRoute.
From Huma Require Import HumaDutNpcDeepIqLayout.
Module NpcDeepIqRead.
Import GprIqMask NpcDeepIqLayout.
Definition chains:=[
[
 Hop (L 32598 155 8) (L 32599 296 64);
 Hop (L 32596 155 7) (L 32597 295 8);
 Hop (L 32594 155 6) (L 32595 288 45);
 Hop (L 32592 155 5) (L 32593 287 89);
 Hop (L 32590 155 4) (L 32591 286 21);
 Hop (L 32586 155 3) (L 32589 279 502);
 Hop (L 32584 155 2) (L 32585 278 635);
 Hop (L 32582 155 1) (L 32583 277 64);
 Hop (L 32580 155 0) (L 32581 270 386);
 Hop (L 32578 154 10) (L 32579 269 553);
 Hop (L 32576 154 9) (L 32577 268 419);
 Hop (L 32574 154 8) (L 32575 268 26);
 Hop (L 32572 154 7) (L 32573 267 596);
 Hop (L 32570 154 6) (L 32571 266 12);
 Hop (L 32568 154 5) (L 32569 251 43);
 Hop (L 32566 154 4) (L 32567 250 193);
 Hop (L 32564 154 3) (L 32565 247 116);
 Hop (L 32562 154 2) (L 32563 222 225);
 Hop (L 32560 154 1) (L 32561 218 242);
 Hop (L 32558 154 0) (L 32559 217 10);
 Hop (L 32555 153 11) (L 32557 197 299);
 Hop (L 32553 153 10) (L 32554 196 403);
 Hop (L 32551 153 9) (L 32552 195 38);
 Hop (L 32549 153 8) (L 32550 193 39);
 Hop (L 32547 153 7) (L 32548 190 557);
 Hop (L 32545 153 6) (L 32546 189 9);
 Hop (L 32543 153 5) (L 32544 163 212);
 Hop (L 32541 153 4) (L 32542 162 84);
 Hop (L 32539 153 3) (L 32540 161 138);
 Hop (L 32537 153 2) (L 32538 160 87);
 Hop (L 32535 153 1) (L 32536 156 1014);
 Hop (L 32534 153 0) (L 32534 153 0)];
[
 Hop (L 32687 189 8) (L 32688 320 19);
 Hop (L 32685 189 7) (L 32686 312 125);
 Hop (L 32683 189 6) (L 32684 307 197);
 Hop (L 32681 189 5) (L 32682 304 271);
 Hop (L 32679 189 4) (L 32680 301 86);
 Hop (L 32677 189 3) (L 32678 296 798);
 Hop (L 32675 189 2) (L 32676 296 63);
 Hop (L 32673 189 1) (L 32674 295 7);
 Hop (L 32671 189 0) (L 32672 288 44);
 Hop (L 32669 188 10) (L 32670 287 88);
 Hop (L 32666 188 9) (L 32667 286 20);
 Hop (L 32664 188 8) (L 32665 279 501);
 Hop (L 32662 188 7) (L 32663 278 634);
 Hop (L 32660 188 6) (L 32661 277 63);
 Hop (L 32658 188 5) (L 32659 270 385);
 Hop (L 32656 188 4) (L 32657 269 552);
 Hop (L 32654 188 3) (L 32655 268 418);
 Hop (L 32652 188 2) (L 32653 268 25);
 Hop (L 32650 188 1) (L 32651 267 595);
 Hop (L 32648 188 0) (L 32649 266 11);
 Hop (L 32646 187 11) (L 32647 251 42);
 Hop (L 32644 187 10) (L 32645 250 192);
 Hop (L 32642 187 9) (L 32643 247 115);
 Hop (L 32640 187 8) (L 32641 222 224);
 Hop (L 32638 187 7) (L 32639 218 241);
 Hop (L 32635 187 6) (L 32636 217 9);
 Hop (L 32633 187 5) (L 32634 197 298);
 Hop (L 32631 187 4) (L 32632 196 402);
 Hop (L 32629 187 3) (L 32630 195 37);
 Hop (L 32627 187 2) (L 32628 193 38);
 Hop (L 32625 187 1) (L 32626 190 556);
 Hop (L 32624 187 0) (L 32624 187 0)]].
Definition route i:=nth i chains [].
Definition cache_pages:=[133;153;154;155;156;160;161;162;163;187;188;189;190;193;195;196;197;217;218;222;247;250;251;266;267;268;269;270;277;278;279;286;287;288;295;296;301;304;307;312;320]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f stored (take i) (route i)) (seq 0 2)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma count i : (i<2)%nat -> List.length (route i)=32%nat.
Proof. intro I. do 2 (destruct i;[reflexivity|]);lia. Qed.
Lemma address i : (i<2)%nat -> arg i=id (top (route i)).
Proof. intro I. do 2 (destruct i;[reflexivity|]);lia. Qed.
Lemma read d st l i :
 observed d st -> (l<2)%nat -> owner st (take l) 32 i ->
 word st (arg l)=held st i.
Proof.
 intros H L V. rewrite (address _ L).
 pose proof (proj1 (forallb_forall _ _) cert l (proj2 (in_seq 2 0 l) ltac:(lia))) as C.
 exact (selected d st H _ _ _ i _ 32 C (count _ L) fields V).
Qed.
End NpcDeepIqRead.
