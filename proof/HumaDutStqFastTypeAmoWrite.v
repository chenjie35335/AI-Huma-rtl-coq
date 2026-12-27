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
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots.
Import StqFastTypeAmoSlots.
Module StqFastTypeAmoWrite.
Definition ports i:=nth i [
 (Merge (ReadZero.L 27538 752 71) (Merge (ReadZero.L 27536 744 1065) (Merge (ReadZero.L 27534 743 985) (Mask (ReadZero.L 27531 704 14) 0 (Tap 27506 64 (Some 0) 524 528))
 (Mask (ReadZero.L 27533 709 11) 1 (Tap 27513 64 (Some 0) 539 851)))
 (Mask (ReadZero.L 27535 714 14) 2 (Tap 27519 64 (Some 0) 573 408)))
 (Mask (ReadZero.L 27537 719 16) 3 (Tap 27526 64 (Some 0) 619 334)));
 (Merge (ReadZero.L 27594 752 72) (Merge (ReadZero.L 27592 744 1066) (Merge (ReadZero.L 27590 743 986) (Mask (ReadZero.L 27588 704 15) 0 (Tap 27506 64 (Some 1) 524 528))
 (Mask (ReadZero.L 27589 709 12) 1 (Tap 27513 64 (Some 1) 539 851)))
 (Mask (ReadZero.L 27591 714 15) 2 (Tap 27519 64 (Some 1) 573 408)))
 (Mask (ReadZero.L 27593 719 17) 3 (Tap 27526 64 (Some 1) 619 334)));
 (Merge (ReadZero.L 27651 752 73) (Merge (ReadZero.L 27649 744 1067) (Merge (ReadZero.L 27647 743 987) (Mask (ReadZero.L 27645 704 16) 0 (Tap 27506 64 (Some 2) 524 528))
 (Mask (ReadZero.L 27646 709 13) 1 (Tap 27513 64 (Some 2) 539 851)))
 (Mask (ReadZero.L 27648 714 16) 2 (Tap 27519 64 (Some 2) 573 408)))
 (Mask (ReadZero.L 27650 720 0) 3 (Tap 27526 64 (Some 2) 619 334)));
 (Merge (ReadZero.L 27709 752 74) (Merge (ReadZero.L 27707 744 1068) (Merge (ReadZero.L 27704 743 988) (Mask (ReadZero.L 27702 704 17) 0 (Tap 27506 64 (Some 3) 524 528))
 (Mask (ReadZero.L 27703 709 14) 1 (Tap 27513 64 (Some 3) 539 851)))
 (Mask (ReadZero.L 27705 714 17) 2 (Tap 27519 64 (Some 3) 573 408)))
 (Mask (ReadZero.L 27708 720 1) 3 (Tap 27526 64 (Some 3) 619 334)));
 (Merge (ReadZero.L 27765 752 75) (Merge (ReadZero.L 27763 744 1069) (Merge (ReadZero.L 27761 743 989) (Mask (ReadZero.L 27759 704 18) 0 (Tap 27506 64 (Some 4) 524 528))
 (Mask (ReadZero.L 27760 709 15) 1 (Tap 27513 64 (Some 4) 539 851)))
 (Mask (ReadZero.L 27762 714 18) 2 (Tap 27519 64 (Some 4) 573 408)))
 (Mask (ReadZero.L 27764 720 2) 3 (Tap 27526 64 (Some 4) 619 334)));
 (Merge (ReadZero.L 27821 752 76) (Merge (ReadZero.L 27819 744 1070) (Merge (ReadZero.L 27817 743 990) (Mask (ReadZero.L 27815 704 19) 0 (Tap 27506 64 (Some 5) 524 528))
 (Mask (ReadZero.L 27816 709 16) 1 (Tap 27513 64 (Some 5) 539 851)))
 (Mask (ReadZero.L 27818 715 0) 2 (Tap 27519 64 (Some 5) 573 408)))
 (Mask (ReadZero.L 27820 720 3) 3 (Tap 27526 64 (Some 5) 619 334)));
 (Merge (ReadZero.L 27878 752 77) (Merge (ReadZero.L 27876 744 1071) (Merge (ReadZero.L 27874 743 991) (Mask (ReadZero.L 27872 704 20) 0 (Tap 27506 64 (Some 6) 524 528))
 (Mask (ReadZero.L 27873 709 17) 1 (Tap 27513 64 (Some 6) 539 851)))
 (Mask (ReadZero.L 27875 715 1) 2 (Tap 27519 64 (Some 6) 573 408)))
 (Mask (ReadZero.L 27877 720 4) 3 (Tap 27526 64 (Some 6) 619 334)));
 (Merge (ReadZero.L 27936 752 78) (Merge (ReadZero.L 27934 744 1072) (Merge (ReadZero.L 27932 743 992) (Mask (ReadZero.L 27930 704 21) 0 (Tap 27506 64 (Some 7) 524 528))
 (Mask (ReadZero.L 27931 709 18) 1 (Tap 27513 64 (Some 7) 539 851)))
 (Mask (ReadZero.L 27933 715 2) 2 (Tap 27519 64 (Some 7) 573 408)))
 (Mask (ReadZero.L 27935 720 5) 3 (Tap 27526 64 (Some 7) 619 334)));
 (Merge (ReadZero.L 27992 752 79) (Merge (ReadZero.L 27990 744 1073) (Merge (ReadZero.L 27988 743 993) (Mask (ReadZero.L 27986 704 22) 0 (Tap 27506 64 (Some 8) 524 528))
 (Mask (ReadZero.L 27987 710 0) 1 (Tap 27513 64 (Some 8) 539 851)))
 (Mask (ReadZero.L 27989 715 3) 2 (Tap 27519 64 (Some 8) 573 408)))
 (Mask (ReadZero.L 27991 720 6) 3 (Tap 27526 64 (Some 8) 619 334)));
 (Merge (ReadZero.L 28048 752 80) (Merge (ReadZero.L 28046 744 1074) (Merge (ReadZero.L 28044 743 994) (Mask (ReadZero.L 28042 704 23) 0 (Tap 27506 64 (Some 9) 524 528))
 (Mask (ReadZero.L 28043 710 1) 1 (Tap 27513 64 (Some 9) 539 851)))
 (Mask (ReadZero.L 28045 715 4) 2 (Tap 27519 64 (Some 9) 573 408)))
 (Mask (ReadZero.L 28047 720 7) 3 (Tap 27526 64 (Some 9) 619 334)));
 (Merge (ReadZero.L 28105 752 81) (Merge (ReadZero.L 28103 744 1075) (Merge (ReadZero.L 28101 743 995) (Mask (ReadZero.L 28098 704 24) 0 (Tap 27506 64 (Some 10) 524 528))
 (Mask (ReadZero.L 28100 710 2) 1 (Tap 27513 64 (Some 10) 539 851)))
 (Mask (ReadZero.L 28102 715 5) 2 (Tap 27519 64 (Some 10) 573 408)))
 (Mask (ReadZero.L 28104 720 8) 3 (Tap 27526 64 (Some 10) 619 334)));
 (Merge (ReadZero.L 28161 752 82) (Merge (ReadZero.L 28159 744 1076) (Merge (ReadZero.L 28157 743 996) (Mask (ReadZero.L 28155 705 0) 0 (Tap 27506 64 (Some 11) 524 528))
 (Mask (ReadZero.L 28156 710 3) 1 (Tap 27513 64 (Some 11) 539 851)))
 (Mask (ReadZero.L 28158 715 6) 2 (Tap 27519 64 (Some 11) 573 408)))
 (Mask (ReadZero.L 28160 720 9) 3 (Tap 27526 64 (Some 11) 619 334)));
 (Merge (ReadZero.L 28217 752 83) (Merge (ReadZero.L 28215 744 1077) (Merge (ReadZero.L 28213 743 997) (Mask (ReadZero.L 28211 705 1) 0 (Tap 27506 64 (Some 12) 524 528))
 (Mask (ReadZero.L 28212 710 4) 1 (Tap 27513 64 (Some 12) 539 851)))
 (Mask (ReadZero.L 28214 715 7) 2 (Tap 27519 64 (Some 12) 573 408)))
 (Mask (ReadZero.L 28216 720 10) 3 (Tap 27526 64 (Some 12) 619 334)));
 (Merge (ReadZero.L 28274 752 84) (Merge (ReadZero.L 28272 744 1078) (Merge (ReadZero.L 28269 743 998) (Mask (ReadZero.L 28267 705 2) 0 (Tap 27506 64 (Some 13) 524 528))
 (Mask (ReadZero.L 28268 710 5) 1 (Tap 27513 64 (Some 13) 539 851)))
 (Mask (ReadZero.L 28270 715 8) 2 (Tap 27519 64 (Some 13) 573 408)))
 (Mask (ReadZero.L 28273 720 11) 3 (Tap 27526 64 (Some 13) 619 334)));
 (Merge (ReadZero.L 28331 752 85) (Merge (ReadZero.L 28329 744 1079) (Merge (ReadZero.L 28327 743 999) (Mask (ReadZero.L 28325 705 3) 0 (Tap 27506 64 (Some 14) 524 528))
 (Mask (ReadZero.L 28326 710 6) 1 (Tap 27513 64 (Some 14) 539 851)))
 (Mask (ReadZero.L 28328 715 9) 2 (Tap 27519 64 (Some 14) 573 408)))
 (Mask (ReadZero.L 28330 720 12) 3 (Tap 27526 64 (Some 14) 619 334)));
 (Merge (ReadZero.L 28388 752 86) (Merge (ReadZero.L 28386 744 1080) (Merge (ReadZero.L 28384 743 1000) (Mask (ReadZero.L 28382 705 4) 0 (Tap 27506 64 (Some 15) 524 528))
 (Mask (ReadZero.L 28383 710 7) 1 (Tap 27513 64 (Some 15) 539 851)))
 (Mask (ReadZero.L 28385 715 10) 2 (Tap 27519 64 (Some 15) 573 408)))
 (Mask (ReadZero.L 28387 721 0) 3 (Tap 27526 64 (Some 15) 619 334)));
 (Merge (ReadZero.L 28445 752 87) (Merge (ReadZero.L 28443 744 1081) (Merge (ReadZero.L 28441 743 1001) (Mask (ReadZero.L 28439 705 5) 0 (Tap 27506 64 (Some 16) 524 528))
 (Mask (ReadZero.L 28440 710 8) 1 (Tap 27513 64 (Some 16) 539 851)))
 (Mask (ReadZero.L 28442 715 11) 2 (Tap 27519 64 (Some 16) 573 408)))
 (Mask (ReadZero.L 28444 721 1) 3 (Tap 27526 64 (Some 16) 619 334)));
 (Merge (ReadZero.L 28502 752 88) (Merge (ReadZero.L 28500 745 0) (Merge (ReadZero.L 28498 743 1002) (Mask (ReadZero.L 28496 705 6) 0 (Tap 27506 64 (Some 17) 524 528))
 (Mask (ReadZero.L 28497 710 9) 1 (Tap 27513 64 (Some 17) 539 851)))
 (Mask (ReadZero.L 28499 715 12) 2 (Tap 27519 64 (Some 17) 573 408)))
 (Mask (ReadZero.L 28501 721 2) 3 (Tap 27526 64 (Some 17) 619 334)));
 (Merge (ReadZero.L 28560 752 89) (Merge (ReadZero.L 28558 745 1) (Merge (ReadZero.L 28556 743 1003) (Mask (ReadZero.L 28554 705 7) 0 (Tap 27506 64 (Some 18) 524 528))
 (Mask (ReadZero.L 28555 710 10) 1 (Tap 27513 64 (Some 18) 539 851)))
 (Mask (ReadZero.L 28557 716 0) 2 (Tap 27519 64 (Some 18) 573 408)))
 (Mask (ReadZero.L 28559 721 3) 3 (Tap 27526 64 (Some 18) 619 334)));
 (Merge (ReadZero.L 28619 752 90) (Merge (ReadZero.L 28617 745 2) (Merge (ReadZero.L 28615 743 1004) (Mask (ReadZero.L 28611 705 8) 0 (Tap 27506 64 (Some 19) 524 528))
 (Mask (ReadZero.L 28614 710 11) 1 (Tap 27513 64 (Some 19) 539 851)))
 (Mask (ReadZero.L 28616 716 1) 2 (Tap 27519 64 (Some 19) 573 408)))
 (Mask (ReadZero.L 28618 721 4) 3 (Tap 27526 64 (Some 19) 619 334)));
 (Merge (ReadZero.L 28678 752 91) (Merge (ReadZero.L 28676 745 3) (Merge (ReadZero.L 28674 743 1005) (Mask (ReadZero.L 28670 705 9) 0 (Tap 27506 64 (Some 20) 524 528))
 (Mask (ReadZero.L 28673 711 0) 1 (Tap 27513 64 (Some 20) 539 851)))
 (Mask (ReadZero.L 28675 716 2) 2 (Tap 27519 64 (Some 20) 573 408)))
 (Mask (ReadZero.L 28677 721 5) 3 (Tap 27526 64 (Some 20) 619 334)));
 (Merge (ReadZero.L 28736 752 92) (Merge (ReadZero.L 28734 745 4) (Merge (ReadZero.L 28732 743 1006) (Mask (ReadZero.L 28729 705 10) 0 (Tap 27506 64 (Some 21) 524 528))
 (Mask (ReadZero.L 28730 711 1) 1 (Tap 27513 64 (Some 21) 539 851)))
 (Mask (ReadZero.L 28733 716 3) 2 (Tap 27519 64 (Some 21) 573 408)))
 (Mask (ReadZero.L 28735 721 6) 3 (Tap 27526 64 (Some 21) 619 334)));
 (Merge (ReadZero.L 28794 752 93) (Merge (ReadZero.L 28792 745 5) (Merge (ReadZero.L 28789 743 1007) (Mask (ReadZero.L 28787 705 11) 0 (Tap 27506 64 (Some 22) 524 528))
 (Mask (ReadZero.L 28788 711 2) 1 (Tap 27513 64 (Some 22) 539 851)))
 (Mask (ReadZero.L 28791 716 4) 2 (Tap 27519 64 (Some 22) 573 408)))
 (Mask (ReadZero.L 28793 721 7) 3 (Tap 27526 64 (Some 22) 619 334)));
 (Merge (ReadZero.L 28853 752 94) (Merge (ReadZero.L 28851 745 6) (Merge (ReadZero.L 28847 743 1008) (Mask (ReadZero.L 28845 706 0) 0 (Tap 27506 64 (Some 23) 524 528))
 (Mask (ReadZero.L 28846 711 3) 1 (Tap 27513 64 (Some 23) 539 851)))
 (Mask (ReadZero.L 28848 716 5) 2 (Tap 27519 64 (Some 23) 573 408)))
 (Mask (ReadZero.L 28852 721 8) 3 (Tap 27526 64 (Some 23) 619 334)));
 (Merge (ReadZero.L 28912 752 95) (Merge (ReadZero.L 28908 745 7) (Merge (ReadZero.L 28906 743 1009) (Mask (ReadZero.L 28904 706 1) 0 (Tap 27506 64 (Some 24) 524 528))
 (Mask (ReadZero.L 28905 711 4) 1 (Tap 27513 64 (Some 24) 539 851)))
 (Mask (ReadZero.L 28907 716 6) 2 (Tap 27519 64 (Some 24) 573 408)))
 (Mask (ReadZero.L 28911 721 9) 3 (Tap 27526 64 (Some 24) 619 334)));
 (Merge (ReadZero.L 28968 752 96) (Merge (ReadZero.L 28966 745 8) (Merge (ReadZero.L 28964 743 1010) (Mask (ReadZero.L 28962 706 2) 0 (Tap 27506 64 (Some 25) 524 528))
 (Mask (ReadZero.L 28963 711 5) 1 (Tap 27513 64 (Some 25) 539 851)))
 (Mask (ReadZero.L 28965 716 7) 2 (Tap 27519 64 (Some 25) 573 408)))
 (Mask (ReadZero.L 28967 721 10) 3 (Tap 27526 64 (Some 25) 619 334)));
 (Merge (ReadZero.L 29024 752 97) (Merge (ReadZero.L 29022 745 9) (Merge (ReadZero.L 29020 743 1011) (Mask (ReadZero.L 29018 706 3) 0 (Tap 27506 64 (Some 26) 524 528))
 (Mask (ReadZero.L 29019 711 6) 1 (Tap 27513 64 (Some 26) 539 851)))
 (Mask (ReadZero.L 29021 716 8) 2 (Tap 27519 64 (Some 26) 573 408)))
 (Mask (ReadZero.L 29023 721 11) 3 (Tap 27526 64 (Some 26) 619 334)));
 (Merge (ReadZero.L 29080 752 98) (Merge (ReadZero.L 29078 745 10) (Merge (ReadZero.L 29076 743 1012) (Mask (ReadZero.L 29074 706 4) 0 (Tap 27506 64 (Some 27) 524 528))
 (Mask (ReadZero.L 29075 711 7) 1 (Tap 27513 64 (Some 27) 539 851)))
 (Mask (ReadZero.L 29077 716 9) 2 (Tap 27519 64 (Some 27) 573 408)))
 (Mask (ReadZero.L 29079 722 0) 3 (Tap 27526 64 (Some 27) 619 334)));
 (Merge (ReadZero.L 29138 752 99) (Merge (ReadZero.L 29136 745 11) (Merge (ReadZero.L 29134 743 1013) (Mask (ReadZero.L 29132 706 5) 0 (Tap 27506 64 (Some 28) 524 528))
 (Mask (ReadZero.L 29133 711 8) 1 (Tap 27513 64 (Some 28) 539 851)))
 (Mask (ReadZero.L 29135 716 10) 2 (Tap 27519 64 (Some 28) 573 408)))
 (Mask (ReadZero.L 29137 722 1) 3 (Tap 27526 64 (Some 28) 619 334)));
 (Merge (ReadZero.L 29195 752 100) (Merge (ReadZero.L 29193 745 12) (Merge (ReadZero.L 29191 743 1014) (Mask (ReadZero.L 29189 706 6) 0 (Tap 27506 64 (Some 29) 524 528))
 (Mask (ReadZero.L 29190 711 9) 1 (Tap 27513 64 (Some 29) 539 851)))
 (Mask (ReadZero.L 29192 716 11) 2 (Tap 27519 64 (Some 29) 573 408)))
 (Mask (ReadZero.L 29194 722 2) 3 (Tap 27526 64 (Some 29) 619 334)));
 (Merge (ReadZero.L 29251 752 101) (Merge (ReadZero.L 29249 745 13) (Merge (ReadZero.L 29247 743 1015) (Mask (ReadZero.L 29245 706 7) 0 (Tap 27506 64 (Some 30) 524 528))
 (Mask (ReadZero.L 29246 711 10) 1 (Tap 27513 64 (Some 30) 539 851)))
 (Mask (ReadZero.L 29248 717 0) 2 (Tap 27519 64 (Some 30) 573 408)))
 (Mask (ReadZero.L 29250 722 3) 3 (Tap 27526 64 (Some 30) 619 334)));
 (Merge (ReadZero.L 29308 752 102) (Merge (ReadZero.L 29306 745 14) (Merge (ReadZero.L 29304 743 1016) (Mask (ReadZero.L 29301 706 8) 0 (Tap 27506 64 (Some 31) 524 528))
 (Mask (ReadZero.L 29302 711 11) 1 (Tap 27513 64 (Some 31) 539 851)))
 (Mask (ReadZero.L 29305 717 1) 2 (Tap 27519 64 (Some 31) 573 408)))
 (Mask (ReadZero.L 29307 722 4) 3 (Tap 27526 64 (Some 31) 619 334)));
 (Merge (ReadZero.L 29365 752 103) (Merge (ReadZero.L 29363 745 15) (Merge (ReadZero.L 29361 743 1017) (Mask (ReadZero.L 29359 706 9) 0 (Tap 27506 64 (Some 32) 524 528))
 (Mask (ReadZero.L 29360 712 0) 1 (Tap 27513 64 (Some 32) 539 851)))
 (Mask (ReadZero.L 29362 717 2) 2 (Tap 27519 64 (Some 32) 573 408)))
 (Mask (ReadZero.L 29364 722 5) 3 (Tap 27526 64 (Some 32) 619 334)));
 (Merge (ReadZero.L 29422 752 104) (Merge (ReadZero.L 29420 745 16) (Merge (ReadZero.L 29418 743 1018) (Mask (ReadZero.L 29416 706 10) 0 (Tap 27506 64 (Some 33) 524 528))
 (Mask (ReadZero.L 29417 712 1) 1 (Tap 27513 64 (Some 33) 539 851)))
 (Mask (ReadZero.L 29419 717 3) 2 (Tap 27519 64 (Some 33) 573 408)))
 (Mask (ReadZero.L 29421 722 6) 3 (Tap 27526 64 (Some 33) 619 334)));
 (Merge (ReadZero.L 29479 752 105) (Merge (ReadZero.L 29476 745 17) (Merge (ReadZero.L 29474 743 1019) (Mask (ReadZero.L 29472 706 11) 0 (Tap 27506 64 (Some 34) 524 528))
 (Mask (ReadZero.L 29473 712 2) 1 (Tap 27513 64 (Some 34) 539 851)))
 (Mask (ReadZero.L 29475 717 4) 2 (Tap 27519 64 (Some 34) 573 408)))
 (Mask (ReadZero.L 29478 722 7) 3 (Tap 27526 64 (Some 34) 619 334)));
 (Merge (ReadZero.L 29535 752 106) (Merge (ReadZero.L 29533 745 18) (Merge (ReadZero.L 29531 743 1020) (Mask (ReadZero.L 29529 707 0) 0 (Tap 27506 64 (Some 35) 524 528))
 (Mask (ReadZero.L 29530 712 3) 1 (Tap 27513 64 (Some 35) 539 851)))
 (Mask (ReadZero.L 29532 717 5) 2 (Tap 27519 64 (Some 35) 573 408)))
 (Mask (ReadZero.L 29534 722 8) 3 (Tap 27526 64 (Some 35) 619 334)));
 (Merge (ReadZero.L 29592 752 107) (Merge (ReadZero.L 29590 745 19) (Merge (ReadZero.L 29588 743 1021) (Mask (ReadZero.L 29586 707 1) 0 (Tap 27506 64 (Some 36) 524 528))
 (Mask (ReadZero.L 29587 712 4) 1 (Tap 27513 64 (Some 36) 539 851)))
 (Mask (ReadZero.L 29589 717 6) 2 (Tap 27519 64 (Some 36) 573 408)))
 (Mask (ReadZero.L 29591 722 9) 3 (Tap 27526 64 (Some 36) 619 334)));
 (Merge (ReadZero.L 29649 752 108) (Merge (ReadZero.L 29647 745 20) (Merge (ReadZero.L 29645 743 1022) (Mask (ReadZero.L 29643 707 2) 0 (Tap 27506 64 (Some 37) 524 528))
 (Mask (ReadZero.L 29644 712 5) 1 (Tap 27513 64 (Some 37) 539 851)))
 (Mask (ReadZero.L 29646 717 7) 2 (Tap 27519 64 (Some 37) 573 408)))
 (Mask (ReadZero.L 29648 722 10) 3 (Tap 27526 64 (Some 37) 619 334)));
 (Merge (ReadZero.L 29706 752 109) (Merge (ReadZero.L 29704 745 21) (Merge (ReadZero.L 29702 743 1023) (Mask (ReadZero.L 29700 707 3) 0 (Tap 27506 64 (Some 38) 524 528))
 (Mask (ReadZero.L 29701 712 6) 1 (Tap 27513 64 (Some 38) 539 851)))
 (Mask (ReadZero.L 29703 717 8) 2 (Tap 27519 64 (Some 38) 573 408)))
 (Mask (ReadZero.L 29705 722 11) 3 (Tap 27526 64 (Some 38) 619 334)));
 (Merge (ReadZero.L 29762 752 110) (Merge (ReadZero.L 29760 745 22) (Merge (ReadZero.L 29758 743 1024) (Mask (ReadZero.L 29756 707 4) 0 (Tap 27506 64 (Some 39) 524 528))
 (Mask (ReadZero.L 29757 712 7) 1 (Tap 27513 64 (Some 39) 539 851)))
 (Mask (ReadZero.L 29759 717 9) 2 (Tap 27519 64 (Some 39) 573 408)))
 (Mask (ReadZero.L 29761 723 0) 3 (Tap 27526 64 (Some 39) 619 334)));
 (Merge (ReadZero.L 29819 752 111) (Merge (ReadZero.L 29817 745 23) (Merge (ReadZero.L 29815 743 1025) (Mask (ReadZero.L 29813 707 5) 0 (Tap 27506 64 (Some 40) 524 528))
 (Mask (ReadZero.L 29814 712 8) 1 (Tap 27513 64 (Some 40) 539 851)))
 (Mask (ReadZero.L 29816 717 10) 2 (Tap 27519 64 (Some 40) 573 408)))
 (Mask (ReadZero.L 29818 723 1) 3 (Tap 27526 64 (Some 40) 619 334)));
 (Merge (ReadZero.L 29877 752 112) (Merge (ReadZero.L 29875 745 24) (Merge (ReadZero.L 29873 743 1026) (Mask (ReadZero.L 29870 707 6) 0 (Tap 27506 64 (Some 41) 524 528))
 (Mask (ReadZero.L 29871 712 9) 1 (Tap 27513 64 (Some 41) 539 851)))
 (Mask (ReadZero.L 29874 717 11) 2 (Tap 27519 64 (Some 41) 573 408)))
 (Mask (ReadZero.L 29876 723 2) 3 (Tap 27526 64 (Some 41) 619 334)));
 (Merge (ReadZero.L 29933 752 113) (Merge (ReadZero.L 29931 745 25) (Merge (ReadZero.L 29929 743 1027) (Mask (ReadZero.L 29927 707 7) 0 (Tap 27506 64 (Some 42) 524 528))
 (Mask (ReadZero.L 29928 712 10) 1 (Tap 27513 64 (Some 42) 539 851)))
 (Mask (ReadZero.L 29930 718 0) 2 (Tap 27519 64 (Some 42) 573 408)))
 (Mask (ReadZero.L 29932 723 3) 3 (Tap 27526 64 (Some 42) 619 334)));
 (Merge (ReadZero.L 29989 752 114) (Merge (ReadZero.L 29987 745 26) (Merge (ReadZero.L 29985 743 1028) (Mask (ReadZero.L 29983 707 8) 0 (Tap 27506 64 (Some 43) 524 528))
 (Mask (ReadZero.L 29984 712 11) 1 (Tap 27513 64 (Some 43) 539 851)))
 (Mask (ReadZero.L 29986 718 1) 2 (Tap 27519 64 (Some 43) 573 408)))
 (Mask (ReadZero.L 29988 723 4) 3 (Tap 27526 64 (Some 43) 619 334)));
 (Merge (ReadZero.L 30046 752 115) (Merge (ReadZero.L 30043 745 27) (Merge (ReadZero.L 30041 743 1029) (Mask (ReadZero.L 30039 707 9) 0 (Tap 27506 64 (Some 44) 524 528))
 (Mask (ReadZero.L 30040 713 0) 1 (Tap 27513 64 (Some 44) 539 851)))
 (Mask (ReadZero.L 30042 718 2) 2 (Tap 27519 64 (Some 44) 573 408)))
 (Mask (ReadZero.L 30045 723 5) 3 (Tap 27526 64 (Some 44) 619 334)));
 (Merge (ReadZero.L 30104 752 116) (Merge (ReadZero.L 30101 745 28) (Merge (ReadZero.L 30099 743 1030) (Mask (ReadZero.L 30097 707 10) 0 (Tap 27506 64 (Some 45) 524 528))
 (Mask (ReadZero.L 30098 713 1) 1 (Tap 27513 64 (Some 45) 539 851)))
 (Mask (ReadZero.L 30100 718 3) 2 (Tap 27519 64 (Some 45) 573 408)))
 (Mask (ReadZero.L 30102 723 6) 3 (Tap 27526 64 (Some 45) 619 334)));
 (Merge (ReadZero.L 30161 752 117) (Merge (ReadZero.L 30159 745 29) (Merge (ReadZero.L 30157 743 1031) (Mask (ReadZero.L 30155 707 11) 0 (Tap 27506 64 (Some 46) 524 528))
 (Mask (ReadZero.L 30156 713 2) 1 (Tap 27513 64 (Some 46) 539 851)))
 (Mask (ReadZero.L 30158 718 4) 2 (Tap 27519 64 (Some 46) 573 408)))
 (Mask (ReadZero.L 30160 723 7) 3 (Tap 27526 64 (Some 46) 619 334)));
 (Merge (ReadZero.L 30219 752 118) (Merge (ReadZero.L 30217 745 30) (Merge (ReadZero.L 30215 743 1032) (Mask (ReadZero.L 30213 708 0) 0 (Tap 27506 64 (Some 47) 524 528))
 (Mask (ReadZero.L 30214 713 3) 1 (Tap 27513 64 (Some 47) 539 851)))
 (Mask (ReadZero.L 30216 718 5) 2 (Tap 27519 64 (Some 47) 573 408)))
 (Mask (ReadZero.L 30218 723 8) 3 (Tap 27526 64 (Some 47) 619 334)));
 (Merge (ReadZero.L 30278 752 119) (Merge (ReadZero.L 30276 745 31) (Merge (ReadZero.L 30274 743 1033) (Mask (ReadZero.L 30272 708 1) 0 (Tap 27506 64 (Some 48) 524 528))
 (Mask (ReadZero.L 30273 713 4) 1 (Tap 27513 64 (Some 48) 539 851)))
 (Mask (ReadZero.L 30275 718 6) 2 (Tap 27519 64 (Some 48) 573 408)))
 (Mask (ReadZero.L 30277 723 9) 3 (Tap 27526 64 (Some 48) 619 334)));
 (Merge (ReadZero.L 30337 752 120) (Merge (ReadZero.L 30335 745 32) (Merge (ReadZero.L 30333 743 1034) (Mask (ReadZero.L 30331 708 2) 0 (Tap 27506 64 (Some 49) 524 528))
 (Mask (ReadZero.L 30332 713 5) 1 (Tap 27513 64 (Some 49) 539 851)))
 (Mask (ReadZero.L 30334 718 7) 2 (Tap 27519 64 (Some 49) 573 408)))
 (Mask (ReadZero.L 30336 723 10) 3 (Tap 27526 64 (Some 49) 619 334)));
 (Merge (ReadZero.L 30396 752 121) (Merge (ReadZero.L 30394 745 33) (Merge (ReadZero.L 30392 743 1035) (Mask (ReadZero.L 30390 708 3) 0 (Tap 27506 64 (Some 50) 524 528))
 (Mask (ReadZero.L 30391 713 6) 1 (Tap 27513 64 (Some 50) 539 851)))
 (Mask (ReadZero.L 30393 718 8) 2 (Tap 27519 64 (Some 50) 573 408)))
 (Mask (ReadZero.L 30395 723 11) 3 (Tap 27526 64 (Some 50) 619 334)));
 (Merge (ReadZero.L 30454 752 122) (Merge (ReadZero.L 30452 745 34) (Merge (ReadZero.L 30450 743 1036) (Mask (ReadZero.L 30448 708 4) 0 (Tap 27506 64 (Some 51) 524 528))
 (Mask (ReadZero.L 30449 713 7) 1 (Tap 27513 64 (Some 51) 539 851)))
 (Mask (ReadZero.L 30451 718 9) 2 (Tap 27519 64 (Some 51) 573 408)))
 (Mask (ReadZero.L 30453 724 0) 3 (Tap 27526 64 (Some 51) 619 334)));
 (Merge (ReadZero.L 30511 752 123) (Merge (ReadZero.L 30509 745 35) (Merge (ReadZero.L 30507 743 1037) (Mask (ReadZero.L 30505 708 5) 0 (Tap 27506 64 (Some 52) 524 528))
 (Mask (ReadZero.L 30506 713 8) 1 (Tap 27513 64 (Some 52) 539 851)))
 (Mask (ReadZero.L 30508 718 10) 2 (Tap 27519 64 (Some 52) 573 408)))
 (Mask (ReadZero.L 30510 724 1) 3 (Tap 27526 64 (Some 52) 619 334)));
 (Merge (ReadZero.L 30568 752 124) (Merge (ReadZero.L 30566 745 36) (Merge (ReadZero.L 30564 743 1038) (Mask (ReadZero.L 30562 708 6) 0 (Tap 27506 64 (Some 53) 524 528))
 (Mask (ReadZero.L 30563 713 9) 1 (Tap 27513 64 (Some 53) 539 851)))
 (Mask (ReadZero.L 30565 718 11) 2 (Tap 27519 64 (Some 53) 573 408)))
 (Mask (ReadZero.L 30567 724 2) 3 (Tap 27526 64 (Some 53) 619 334)));
 (Merge (ReadZero.L 30626 752 125) (Merge (ReadZero.L 30623 745 37) (Merge (ReadZero.L 30621 743 1039) (Mask (ReadZero.L 30619 708 7) 0 (Tap 27506 64 (Some 54) 524 528))
 (Mask (ReadZero.L 30620 713 10) 1 (Tap 27513 64 (Some 54) 539 851)))
 (Mask (ReadZero.L 30622 719 0) 2 (Tap 27519 64 (Some 54) 573 408)))
 (Mask (ReadZero.L 30625 724 3) 3 (Tap 27526 64 (Some 54) 619 334)));
 (Merge (ReadZero.L 30682 752 126) (Merge (ReadZero.L 30680 745 38) (Merge (ReadZero.L 30678 743 1040) (Mask (ReadZero.L 30676 708 8) 0 (Tap 27506 64 (Some 55) 524 528))
 (Mask (ReadZero.L 30677 713 11) 1 (Tap 27513 64 (Some 55) 539 851)))
 (Mask (ReadZero.L 30679 719 1) 2 (Tap 27519 64 (Some 55) 573 408)))
 (Mask (ReadZero.L 30681 724 4) 3 (Tap 27526 64 (Some 55) 619 334)));
 (Merge (ReadZero.L 30738 752 127) (Merge (ReadZero.L 30736 745 39) (Merge (ReadZero.L 30734 743 1041) (Mask (ReadZero.L 30732 708 9) 0 (Tap 27506 64 (Some 56) 524 528))
 (Mask (ReadZero.L 30733 714 0) 1 (Tap 27513 64 (Some 56) 539 851)))
 (Mask (ReadZero.L 30735 719 2) 2 (Tap 27519 64 (Some 56) 573 408)))
 (Mask (ReadZero.L 30737 724 5) 3 (Tap 27526 64 (Some 56) 619 334)));
 (Merge (ReadZero.L 30795 752 128) (Merge (ReadZero.L 30793 745 40) (Merge (ReadZero.L 30791 743 1042) (Mask (ReadZero.L 30789 708 10) 0 (Tap 27506 64 (Some 57) 524 528))
 (Mask (ReadZero.L 30790 714 1) 1 (Tap 27513 64 (Some 57) 539 851)))
 (Mask (ReadZero.L 30792 719 3) 2 (Tap 27519 64 (Some 57) 573 408)))
 (Mask (ReadZero.L 30794 724 6) 3 (Tap 27526 64 (Some 57) 619 334)));
 (Merge (ReadZero.L 30853 752 129) (Merge (ReadZero.L 30851 745 41) (Merge (ReadZero.L 30849 743 1043) (Mask (ReadZero.L 30847 708 11) 0 (Tap 27506 64 (Some 58) 524 528))
 (Mask (ReadZero.L 30848 714 2) 1 (Tap 27513 64 (Some 58) 539 851)))
 (Mask (ReadZero.L 30850 719 4) 2 (Tap 27519 64 (Some 58) 573 408)))
 (Mask (ReadZero.L 30852 724 7) 3 (Tap 27526 64 (Some 58) 619 334)));
 (Merge (ReadZero.L 30909 752 130) (Merge (ReadZero.L 30907 745 42) (Merge (ReadZero.L 30905 743 1044) (Mask (ReadZero.L 30903 709 0) 0 (Tap 27506 64 (Some 59) 524 528))
 (Mask (ReadZero.L 30904 714 3) 1 (Tap 27513 64 (Some 59) 539 851)))
 (Mask (ReadZero.L 30906 719 5) 2 (Tap 27519 64 (Some 59) 573 408)))
 (Mask (ReadZero.L 30908 724 8) 3 (Tap 27526 64 (Some 59) 619 334)));
 (Merge (ReadZero.L 30965 752 131) (Merge (ReadZero.L 30963 745 43) (Merge (ReadZero.L 30961 743 1045) (Mask (ReadZero.L 30959 709 1) 0 (Tap 27506 64 (Some 60) 524 528))
 (Mask (ReadZero.L 30960 714 4) 1 (Tap 27513 64 (Some 60) 539 851)))
 (Mask (ReadZero.L 30962 719 6) 2 (Tap 27519 64 (Some 60) 573 408)))
 (Mask (ReadZero.L 30964 724 9) 3 (Tap 27526 64 (Some 60) 619 334)));
 (Merge (ReadZero.L 31023 752 132) (Merge (ReadZero.L 31021 745 44) (Merge (ReadZero.L 31019 743 1046) (Mask (ReadZero.L 31016 709 2) 0 (Tap 27506 64 (Some 61) 524 528))
 (Mask (ReadZero.L 31017 714 5) 1 (Tap 27513 64 (Some 61) 539 851)))
 (Mask (ReadZero.L 31020 719 7) 2 (Tap 27519 64 (Some 61) 573 408)))
 (Mask (ReadZero.L 31022 724 10) 3 (Tap 27526 64 (Some 61) 619 334)));
 (Merge (ReadZero.L 31080 752 133) (Merge (ReadZero.L 31078 745 45) (Merge (ReadZero.L 31076 743 1047) (Mask (ReadZero.L 31074 709 3) 0 (Tap 27506 64 (Some 62) 524 528))
 (Mask (ReadZero.L 31075 714 6) 1 (Tap 27513 64 (Some 62) 539 851)))
 (Mask (ReadZero.L 31077 719 8) 2 (Tap 27519 64 (Some 62) 573 408)))
 (Mask (ReadZero.L 31079 724 11) 3 (Tap 27526 64 (Some 62) 619 334)));
 (Merge (ReadZero.L 31136 752 134) (Merge (ReadZero.L 31134 745 46) (Merge (ReadZero.L 31132 743 1048) (Mask (ReadZero.L 31130 709 4) 0 (Tap 27506 64 (Some 63) 524 528))
 (Mask (ReadZero.L 31131 714 7) 1 (Tap 27513 64 (Some 63) 539 851)))
 (Mask (ReadZero.L 31133 719 9) 2 (Tap 27519 64 (Some 63) 573 408)))
 (Mask (ReadZero.L 31135 725 0) 3 (Tap 27526 64 (Some 63) 619 334)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[524;539;573;619;704;705;706;707;708;709;710;711;712;713;714;715;716;717;718;719;720;721;722;723;724;725;743;744;745;752]%nat.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 165 fresh 4 (ports i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<64)%nat -> verify (cache pages) 165 fresh 4 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<64)%nat -> hit st (ports i) 127 ->
 exists k, (k<4)%nat /\ route st (ports i) k /\ data st (fresh k) 127.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 165 fresh 4 127 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (input_port j J)) (pins i I))).
Qed.
End StqFastTypeAmoWrite.
