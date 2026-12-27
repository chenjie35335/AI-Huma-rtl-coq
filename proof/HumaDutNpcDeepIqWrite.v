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
Module NpcDeepIqWrite.
Import GprIqMask NpcDeepIqLayout.
Definition chains:=[
[
 Hop (L 32821 740 8) (L 32822 756 64);
 Hop (L 32819 737 14) (L 32820 753 50);
 Hop (L 32817 735 7) (L 32818 745 87);
 Hop (L 32815 732 13) (L 32816 743 1089);
 Hop (L 32814 730 0) (L 32814 730 0)];
[
 Hop (L 32882 740 9) (L 32883 756 65);
 Hop (L 32880 737 15) (L 32881 753 51);
 Hop (L 32878 735 8) (L 32879 745 88);
 Hop (L 32876 732 14) (L 32877 743 1090);
 Hop (L 32875 730 1) (L 32875 730 1)];
[
 Hop (L 32941 740 10) (L 32942 756 66);
 Hop (L 32939 737 16) (L 32940 753 52);
 Hop (L 32937 735 9) (L 32938 745 89);
 Hop (L 32935 732 15) (L 32936 743 1091);
 Hop (L 32934 730 2) (L 32934 730 2)];
[
 Hop (L 33001 740 11) (L 33002 756 67);
 Hop (L 32999 737 17) (L 33000 753 53);
 Hop (L 32996 735 10) (L 32998 745 90);
 Hop (L 32994 732 16) (L 32995 743 1092);
 Hop (L 32993 730 3) (L 32993 730 3)];
[
 Hop (L 33061 740 12) (L 33062 756 68);
 Hop (L 33059 737 18) (L 33060 753 54);
 Hop (L 33057 735 11) (L 33058 745 91);
 Hop (L 33055 732 17) (L 33056 743 1093);
 Hop (L 33054 730 4) (L 33054 730 4)];
[
 Hop (L 33123 740 13) (L 33124 756 69);
 Hop (L 33121 738 0) (L 33122 753 55);
 Hop (L 33119 735 12) (L 33120 745 92);
 Hop (L 33117 732 18) (L 33118 743 1094);
 Hop (L 33116 730 5) (L 33116 730 5)];
[
 Hop (L 33184 740 14) (L 33186 756 70);
 Hop (L 33182 738 1) (L 33183 753 56);
 Hop (L 33180 735 13) (L 33181 745 93);
 Hop (L 33178 733 0) (L 33179 743 1095);
 Hop (L 33177 730 6) (L 33177 730 6)];
[
 Hop (L 33246 740 15) (L 33247 756 71);
 Hop (L 33243 738 2) (L 33245 753 57);
 Hop (L 33241 735 14) (L 33242 745 94);
 Hop (L 33239 733 1) (L 33240 743 1096);
 Hop (L 33238 730 7) (L 33238 730 7)];
[
 Hop (L 33308 740 16) (L 33309 756 72);
 Hop (L 33306 738 3) (L 33307 753 58);
 Hop (L 33303 735 15) (L 33305 745 95);
 Hop (L 33301 733 2) (L 33302 743 1097);
 Hop (L 33300 730 8) (L 33300 730 8)];
[
 Hop (L 33370 740 17) (L 33371 756 73);
 Hop (L 33368 738 4) (L 33369 753 59);
 Hop (L 33366 735 16) (L 33367 745 96);
 Hop (L 33363 733 3) (L 33365 743 1098);
 Hop (L 33362 730 9) (L 33362 730 9)];
[
 Hop (L 33431 740 18) (L 33432 756 74);
 Hop (L 33429 738 5) (L 33430 753 60);
 Hop (L 33427 735 17) (L 33428 745 97);
 Hop (L 33425 733 4) (L 33426 743 1099);
 Hop (L 33423 730 10) (L 33423 730 10)];
[
 Hop (L 33492 741 0) (L 33493 756 75);
 Hop (L 33490 738 6) (L 33491 753 61);
 Hop (L 33488 735 18) (L 33489 745 98);
 Hop (L 33486 733 5) (L 33487 743 1100);
 Hop (L 33485 730 11) (L 33485 730 11)];
[
 Hop (L 33552 741 1) (L 33553 756 76);
 Hop (L 33550 738 7) (L 33551 753 62);
 Hop (L 33548 736 0) (L 33549 745 99);
 Hop (L 33546 733 6) (L 33547 743 1101);
 Hop (L 33545 730 12) (L 33545 730 12)];
[
 Hop (L 33613 741 2) (L 33614 756 77);
 Hop (L 33611 738 8) (L 33612 753 63);
 Hop (L 33608 736 1) (L 33610 745 100);
 Hop (L 33606 733 7) (L 33607 743 1102);
 Hop (L 33605 731 0) (L 33605 731 0)];
[
 Hop (L 33672 741 3) (L 33673 756 78);
 Hop (L 33670 738 9) (L 33671 753 64);
 Hop (L 33668 736 2) (L 33669 745 101);
 Hop (L 33666 733 8) (L 33667 743 1103);
 Hop (L 33665 731 1) (L 33665 731 1)];
[
 Hop (L 33731 741 4) (L 33732 756 79);
 Hop (L 33729 738 10) (L 33730 753 65);
 Hop (L 33727 736 3) (L 33728 745 102);
 Hop (L 33725 733 9) (L 33726 743 1104);
 Hop (L 33724 731 2) (L 33724 731 2)];
[
 Hop (L 33791 741 5) (L 33792 756 80);
 Hop (L 33789 738 11) (L 33790 753 66);
 Hop (L 33787 736 4) (L 33788 745 103);
 Hop (L 33785 733 10) (L 33786 743 1105);
 Hop (L 33784 731 3) (L 33784 731 3)];
[
 Hop (L 33850 741 6) (L 33851 756 81);
 Hop (L 33848 738 12) (L 33849 753 67);
 Hop (L 33846 736 5) (L 33847 745 104);
 Hop (L 33844 733 11) (L 33845 743 1106);
 Hop (L 33843 731 4) (L 33843 731 4)];
[
 Hop (L 33910 741 7) (L 33911 756 82);
 Hop (L 33908 739 0) (L 33909 753 68);
 Hop (L 33905 736 6) (L 33907 745 105);
 Hop (L 33903 733 12) (L 33904 743 1107);
 Hop (L 33902 731 5) (L 33902 731 5)];
[
 Hop (L 33969 741 8) (L 33970 756 83);
 Hop (L 33967 739 1) (L 33968 753 69);
 Hop (L 33965 736 7) (L 33966 745 106);
 Hop (L 33963 734 0) (L 33964 743 1108);
 Hop (L 33962 731 6) (L 33962 731 6)];
[
 Hop (L 34029 741 9) (L 34030 756 84);
 Hop (L 34027 739 2) (L 34028 753 70);
 Hop (L 34025 736 8) (L 34026 745 107);
 Hop (L 34023 734 1) (L 34024 743 1109);
 Hop (L 34022 731 7) (L 34022 731 7)];
[
 Hop (L 34090 741 10) (L 34091 756 85);
 Hop (L 34088 739 3) (L 34089 753 71);
 Hop (L 34086 736 9) (L 34087 745 108);
 Hop (L 34084 734 2) (L 34085 743 1110);
 Hop (L 34083 731 8) (L 34083 731 8)];
[
 Hop (L 34150 741 11) (L 34151 756 86);
 Hop (L 34148 739 4) (L 34149 753 72);
 Hop (L 34146 736 10) (L 34147 745 109);
 Hop (L 34144 734 3) (L 34145 743 1111);
 Hop (L 34143 731 9) (L 34143 731 9)];
[
 Hop (L 34210 742 0) (L 34211 756 87);
 Hop (L 34208 739 5) (L 34209 753 73);
 Hop (L 34205 736 11) (L 34207 745 110);
 Hop (L 34203 734 4) (L 34204 743 1112);
 Hop (L 34202 731 10) (L 34202 731 10)];
[
 Hop (L 34269 742 1) (L 34270 756 88);
 Hop (L 34267 739 6) (L 34268 753 74);
 Hop (L 34265 737 0) (L 34266 745 111);
 Hop (L 34263 734 5) (L 34264 743 1113);
 Hop (L 34262 731 11) (L 34262 731 11)];
[
 Hop (L 34329 742 2) (L 34330 756 89);
 Hop (L 34327 739 7) (L 34328 753 75);
 Hop (L 34325 737 1) (L 34326 745 112);
 Hop (L 34323 734 6) (L 34324 743 1114);
 Hop (L 34322 732 0) (L 34322 732 0)];
[
 Hop (L 34390 742 3) (L 34391 756 90);
 Hop (L 34388 739 8) (L 34389 753 76);
 Hop (L 34386 737 2) (L 34387 745 113);
 Hop (L 34384 734 7) (L 34385 743 1115);
 Hop (L 34383 732 1) (L 34383 732 1)];
[
 Hop (L 34449 742 4) (L 34450 756 91);
 Hop (L 34447 739 9) (L 34448 753 77);
 Hop (L 34445 737 3) (L 34446 745 114);
 Hop (L 34443 734 8) (L 34444 743 1116);
 Hop (L 34442 732 2) (L 34442 732 2)];
[
 Hop (L 34509 742 5) (L 34510 756 92);
 Hop (L 34507 739 10) (L 34508 753 78);
 Hop (L 34504 737 4) (L 34506 745 115);
 Hop (L 34502 734 9) (L 34503 743 1117);
 Hop (L 34501 732 3) (L 34501 732 3)];
[
 Hop (L 34569 742 6) (L 34570 756 93);
 Hop (L 34567 739 11) (L 34568 753 79);
 Hop (L 34565 737 5) (L 34566 745 116);
 Hop (L 34563 734 10) (L 34564 743 1118);
 Hop (L 34562 732 4) (L 34562 732 4)];
[
 Hop (L 34629 742 7) (L 34630 756 94);
 Hop (L 34627 740 0) (L 34628 753 80);
 Hop (L 34625 737 6) (L 34626 745 117);
 Hop (L 34623 734 11) (L 34624 743 1119);
 Hop (L 34622 732 5) (L 34622 732 5)];
[
 Hop (L 34690 742 8) (L 34692 756 95);
 Hop (L 34688 740 1) (L 34689 753 81);
 Hop (L 34686 737 7) (L 34687 745 118);
 Hop (L 34684 735 0) (L 34685 743 1120);
 Hop (L 34683 732 6) (L 34683 732 6)]].
Definition route i:=nth i chains [].
Definition cache_pages:=[523;538;570;618;641;730;731;732;733;734;735;736;737;738;739;740;741;742;743;745;753;756]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f incoming (put i) (route i)) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma count i : (i<32)%nat -> List.length (route i)=5%nat.
Proof. intro I. do 32 (destruct i;[reflexivity|]);lia. Qed.
Lemma write d st i j :
 observed d st -> (i<32)%nat -> owner st (put i) 5 j ->
 word st (id (top (route i)))=GprOpIqPacket.payload (word st (NpcDeepIqLayout.port j)).
Proof.
 intros H I V.
 pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 32 0 i) ltac:(lia))) as C.
 exact (selected d st H _ _ _ j _ 5 C (count _ I) data V).
Qed.
End NpcDeepIqWrite.
