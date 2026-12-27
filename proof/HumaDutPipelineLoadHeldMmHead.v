From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmLdq.
From Huma Require Import HumaDutLoadAddress HumaDutExLoadResponse HumaDutReadRoute.
Module PipelineLoadHeldMmHead.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
Local Opaque wires ExLoadArray.base.
Record path:=Row {hi:link;lo:link;both:link;owner:link;wrap:link;snap:link}.
Definition rows:=[
Row (L 129842 352 47) (L 129843 94 730) (L 129844 104 635) (L 245632 855 781) (L 245636 855 785) (L 245637 855 786);
Row (L 130257 352 48) (L 130258 94 731) (L 130259 104 636) (L 245907 855 1056) (L 245911 855 1060) (L 245912 855 1061);
Row (L 130672 352 49) (L 130673 94 732) (L 130674 104 637) (L 246182 855 1331) (L 246186 855 1335) (L 246187 855 1336);
Row (L 131085 352 50) (L 131086 94 733) (L 131087 104 638) (L 246457 855 1606) (L 246461 855 1610) (L 246462 855 1611);
Row (L 131485 352 51) (L 131486 94 734) (L 131487 104 639) (L 246732 856 222) (L 246736 856 226) (L 246737 856 227);
Row (L 131886 352 52) (L 131888 94 735) (L 131889 104 640) (L 247007 856 497) (L 247011 856 501) (L 247012 856 502);
Row (L 132304 352 53) (L 132305 94 736) (L 132306 104 641) (L 247132 856 622) (L 247136 856 626) (L 247137 856 627);
Row (L 132679 352 54) (L 132680 94 737) (L 132681 104 642) (L 247157 856 647) (L 247161 856 651) (L 247162 856 652);
Row (L 133058 352 55) (L 133059 94 738) (L 133060 104 643) (L 247182 856 672) (L 247186 856 676) (L 247187 856 677);
Row (L 133456 352 56) (L 133457 94 739) (L 133458 104 644) (L 247207 856 697) (L 247211 856 701) (L 247212 856 702);
Row (L 133841 352 57) (L 133842 94 740) (L 133843 104 645) (L 245657 855 806) (L 245661 855 810) (L 245662 855 811);
Row (L 134277 352 58) (L 134278 94 741) (L 134279 104 646) (L 245682 855 831) (L 245686 855 835) (L 245687 855 836);
Row (L 134714 352 59) (L 134715 94 742) (L 134716 104 647) (L 245707 855 856) (L 245711 855 860) (L 245712 855 861);
Row (L 135112 352 60) (L 135113 94 743) (L 135114 104 648) (L 245732 855 881) (L 245736 855 885) (L 245737 855 886);
Row (L 135500 352 61) (L 135501 94 744) (L 135502 104 649) (L 245757 855 906) (L 245761 855 910) (L 245762 855 911);
Row (L 135898 352 62) (L 135901 94 745) (L 135902 104 650) (L 245782 855 931) (L 245786 855 935) (L 245787 855 936);
Row (L 136281 352 63) (L 136282 94 746) (L 136283 104 651) (L 245807 855 956) (L 245811 855 960) (L 245812 855 961);
Row (L 136712 352 64) (L 136713 94 747) (L 136714 104 652) (L 245832 855 981) (L 245836 855 985) (L 245837 855 986);
Row (L 137148 352 65) (L 137149 94 748) (L 137151 104 653) (L 245857 855 1006) (L 245861 855 1010) (L 245862 855 1011);
Row (L 137557 352 66) (L 137558 94 749) (L 137559 104 654) (L 245882 855 1031) (L 245886 855 1035) (L 245887 855 1036);
Row (L 137943 352 67) (L 137944 94 750) (L 137945 104 655) (L 245932 855 1081) (L 245936 855 1085) (L 245937 855 1086);
Row (L 138342 352 68) (L 138343 94 751) (L 138344 104 656) (L 245957 855 1106) (L 245961 855 1110) (L 245962 855 1111);
Row (L 138731 352 69) (L 138732 94 752) (L 138733 104 657) (L 245982 855 1131) (L 245986 855 1135) (L 245987 855 1136);
Row (L 139148 352 70) (L 139149 94 753) (L 139150 104 658) (L 246007 855 1156) (L 246011 855 1160) (L 246012 855 1161);
Row (L 139582 352 71) (L 139583 94 754) (L 139584 104 659) (L 246032 855 1181) (L 246036 855 1185) (L 246037 855 1186);
Row (L 139997 352 72) (L 139998 94 755) (L 139999 104 660) (L 246057 855 1206) (L 246061 855 1210) (L 246062 855 1211);
Row (L 140391 352 73) (L 140392 94 756) (L 140393 104 661) (L 246082 855 1231) (L 246086 855 1235) (L 246087 855 1236);
Row (L 140788 352 74) (L 140789 94 757) (L 140790 104 662) (L 246107 855 1256) (L 246111 855 1260) (L 246112 855 1261);
Row (L 141182 352 75) (L 141183 94 758) (L 141184 104 663) (L 246132 855 1281) (L 246136 855 1285) (L 246137 855 1286);
Row (L 141583 352 76) (L 141584 94 759) (L 141585 104 664) (L 246157 855 1306) (L 246161 855 1310) (L 246162 855 1311);
Row (L 142020 352 77) (L 142021 94 760) (L 142022 104 665) (L 246207 855 1356) (L 246211 855 1360) (L 246212 855 1361);
Row (L 142450 352 78) (L 142451 94 761) (L 142452 104 666) (L 246232 855 1381) (L 246236 855 1385) (L 246237 855 1386);
Row (L 142843 352 79) (L 142844 94 762) (L 142845 104 667) (L 246257 855 1406) (L 246261 855 1410) (L 246262 855 1411);
Row (L 143230 352 80) (L 143231 94 763) (L 143232 104 668) (L 246282 855 1431) (L 246286 855 1435) (L 246287 855 1436);
Row (L 143631 352 81) (L 143632 94 764) (L 143633 104 669) (L 246307 855 1456) (L 246311 855 1460) (L 246312 855 1461);
Row (L 144018 352 82) (L 144020 94 765) (L 144021 104 670) (L 246332 855 1481) (L 246336 855 1485) (L 246337 855 1486);
Row (L 144454 352 83) (L 144455 94 766) (L 144456 104 671) (L 246357 855 1506) (L 246361 855 1510) (L 246362 855 1511);
Row (L 144888 352 84) (L 144889 94 767) (L 144890 104 672) (L 246382 855 1531) (L 246386 855 1535) (L 246387 855 1536);
Row (L 145295 352 85) (L 145296 94 768) (L 145297 104 673) (L 246407 855 1556) (L 246411 855 1560) (L 246412 855 1561);
Row (L 145673 352 86) (L 145674 94 769) (L 145675 104 674) (L 246432 855 1581) (L 246436 855 1585) (L 246437 855 1586);
Row (L 146073 352 87) (L 146074 94 770) (L 146075 104 675) (L 246482 855 1631) (L 246486 855 1635) (L 246487 855 1636);
Row (L 146459 352 88) (L 146460 94 771) (L 146461 104 676) (L 246507 855 1656) (L 246511 856 1) (L 246512 856 2);
Row (L 146897 352 89) (L 146898 94 772) (L 146899 104 677) (L 246532 856 22) (L 246536 856 26) (L 246537 856 27);
Row (L 147331 352 90) (L 147332 94 773) (L 147333 104 678) (L 246557 856 47) (L 246561 856 51) (L 246562 856 52);
Row (L 147731 352 91) (L 147732 94 774) (L 147733 104 679) (L 246582 856 72) (L 246586 856 76) (L 246587 856 77);
Row (L 148116 352 92) (L 148118 94 775) (L 148119 104 680) (L 246607 856 97) (L 246611 856 101) (L 246612 856 102);
Row (L 148516 352 93) (L 148517 94 776) (L 148518 104 681) (L 246632 856 122) (L 246636 856 126) (L 246637 856 127);
Row (L 148897 352 94) (L 148898 94 777) (L 148899 104 682) (L 246657 856 147) (L 246661 856 151) (L 246662 856 152);
Row (L 149330 352 95) (L 149331 94 778) (L 149333 104 683) (L 246682 856 172) (L 246686 856 176) (L 246687 856 177);
Row (L 149768 352 96) (L 149769 94 779) (L 149770 104 684) (L 246707 856 197) (L 246711 856 201) (L 246712 856 202);
Row (L 150174 352 97) (L 150175 94 780) (L 150176 104 685) (L 246757 856 247) (L 246761 856 251) (L 246762 856 252);
Row (L 150559 352 98) (L 150560 94 781) (L 150561 104 686) (L 246782 856 272) (L 246786 856 276) (L 246787 856 277);
Row (L 150958 352 99) (L 150959 94 782) (L 150960 104 687) (L 246807 856 297) (L 246811 856 301) (L 246812 856 302);
Row (L 151345 352 100) (L 151346 94 783) (L 151347 104 688) (L 246832 856 322) (L 246836 856 326) (L 246837 856 327);
Row (L 151767 352 101) (L 151768 94 784) (L 151769 104 689) (L 246857 856 347) (L 246861 856 351) (L 246862 856 352);
Row (L 152202 352 102) (L 152204 94 785) (L 152205 104 690) (L 246882 856 372) (L 246886 856 376) (L 246887 856 377);
Row (L 152614 352 103) (L 152615 94 786) (L 152616 104 691) (L 246907 856 397) (L 246911 856 401) (L 246912 856 402);
Row (L 153010 352 104) (L 153011 94 787) (L 153012 104 692) (L 246932 856 422) (L 246936 856 426) (L 246937 856 427);
Row (L 153412 352 105) (L 153413 94 788) (L 153414 104 693) (L 246957 856 447) (L 246961 856 451) (L 246962 856 452);
Row (L 153813 352 106) (L 153814 94 789) (L 153815 104 694) (L 246982 856 472) (L 246986 856 476) (L 246987 856 477);
Row (L 154222 352 107) (L 154223 94 790) (L 154224 104 695) (L 247032 856 522) (L 247036 856 526) (L 247037 856 527);
Row (L 154619 352 108) (L 154620 94 791) (L 154621 104 696) (L 247057 856 547) (L 247061 856 551) (L 247062 856 552);
Row (L 155027 352 109) (L 155028 94 792) (L 155029 104 697) (L 247082 856 572) (L 247086 856 576) (L 247087 856 577);
Row (L 155481 352 110) (L 155482 94 793) (L 155483 104 698) (L 247107 856 597) (L 247111 856 601) (L 247112 856 602)].
Definition bank q:=nth (Z.to_nat q) rows (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition pages:=[12; 13; 94; 104; 352; 355; 855; 856]%nat.
Definition memo:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition cmp (a b:RV.expr):=VExprBinOp VBinEq a b.
Definition check f n:=let q:=Z.of_nat n in let r:=bank q in
 (id(owner r)=?LdOwnerRead.ff q 14) && (id(wrap r)=?LdOwnerRead.ff q 18) && (id(snap r)=?LdOwnerRead.ff q 19) &&
 widthb f (owner r) 7 && widthb f (wrap r) 1 && widthb f (snap r) 6 &&
 drive f (hi r) 1 (cmp (node 322243) (op(owner r))) &&
 drive f (lo r) 1 (cmp (node 58620) (op(owner r))) &&
 drive f (both r) 1 (la (node 57662) (op(lo r))) &&
 drive f (wires q 61%nat) 1 (VExprCond (node 322242) (op(hi r)) (op(both r))) &&
 drive f (wires q 62%nat) 1 (cmp (join 7 6 (op(wrap r)) (op(snap r))) (join 7 6 (node 247223) (node 247224))).
Lemma verified: forallb (check (ResultCheck.cache memo)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineLoadHeldMmHead.
