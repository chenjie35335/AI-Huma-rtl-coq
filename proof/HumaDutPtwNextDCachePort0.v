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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDport HumaDutPtwNextDCache.
Module PtwDCachePort0.
Import PtwDrobCheck PtwDCache.
Definition w k p n := L k (Z.to_nat p) (Z.to_nat n).
Definition table := [
((PtwDport.Port (w 340965 817 980) (w 199282 565 130) (w 340964 817 816) (w 340963 817 733) (w 386470 10 1384) (w 199988 642 896) (w 340752 817 651)),(w 90355 577 509),[
  Way 63 (w 340752 817 651) (w 340751 817 568) (w 340749 817 482) (w 386330 10 1244) (w 386329 10 1243);
  Way 62 (w 340755 817 397) (w 340754 817 313) (w 340753 817 225) (w 386332 10 1246) (w 386331 10 1245);
  Way 61 (w 340758 817 133) (w 340757 817 41) (w 340756 816 821) (w 386334 10 1248) (w 386333 10 1247);
  Way 60 (w 340761 816 589) (w 340760 816 224) (w 340759 815 639) (w 386336 10 1250) (w 386335 10 1249);
  Way 59 (w 340765 815 341) (w 340764 814 201) (w 340763 812 709) (w 386338 10 1252) (w 386337 10 1251);
  Way 58 (w 340768 812 408) (w 340767 811 437) (w 340766 811 343) (w 386340 10 1254) (w 386339 10 1253);
  Way 57 (w 340772 811 251) (w 340770 811 100) (w 340769 811 10) (w 386343 10 1257) (w 386341 10 1255);
  Way 56 (w 340775 810 82) (w 340774 809 580) (w 340773 809 232) (w 386345 10 1259) (w 386344 10 1258);
  Way 55 (w 340778 809 84) (w 340777 809 3) (w 340776 808 970) (w 386347 10 1261) (w 386346 10 1260);
  Way 54 (w 340782 808 817) (w 340781 808 534) (w 340780 808 245) (w 386350 10 1264) (w 386349 10 1263);
  Way 53 (w 340785 808 87) (w 340784 807 448) (w 340783 807 411) (w 386352 10 1266) (w 386351 10 1265);
  Way 52 (w 340789 807 385) (w 340787 807 366) (w 340786 807 345) (w 386354 10 1268) (w 386353 10 1267);
  Way 51 (w 340792 807 325) (w 340791 807 304) (w 340790 807 283) (w 386356 10 1270) (w 386355 10 1269);
  Way 50 (w 340795 807 263) (w 340794 807 243) (w 340793 807 224) (w 386358 10 1272) (w 386357 10 1271);
  Way 49 (w 340800 807 206) (w 340799 807 188) (w 340798 807 170) (w 386361 10 1275) (w 386360 10 1274);
  Way 48 (w 340803 807 148) (w 340802 807 104) (w 340801 807 63) (w 386363 10 1277) (w 386362 10 1276);
  Way 47 (w 340807 807 22) (w 340805 806 825) (w 340804 806 716) (w 386366 10 1280) (w 386364 10 1278);
  Way 46 (w 340810 806 690) (w 340809 806 660) (w 340808 806 574) (w 386368 10 1282) (w 386367 10 1281);
  Way 45 (w 340813 806 227) (w 340812 805 591) (w 340811 805 314) (w 386370 10 1284) (w 386369 10 1283);
  Way 44 (w 340816 805 199) (w 340815 805 146) (w 340814 805 127) (w 386372 10 1286) (w 386371 10 1285);
  Way 43 (w 340819 805 103) (w 340818 805 80) (w 340817 805 50) (w 386374 10 1288) (w 386373 10 1287);
  Way 42 (w 340823 805 13) (w 340821 804 498) (w 340820 804 458) (w 386376 10 1290) (w 386375 10 1289);
  Way 41 (w 340826 804 423) (w 340825 804 376) (w 340824 804 281) (w 386378 10 1292) (w 386377 10 1291);
  Way 40 (w 340829 804 189) (w 340828 804 97) (w 340827 803 743) (w 386380 10 1294) (w 386379 10 1293);
  Way 39 (w 340833 803 634) (w 340832 803 524) (w 340831 803 352) (w 386383 10 1297) (w 386382 10 1296);
  Way 38 (w 340836 803 115) (w 340835 802 428) (w 340834 802 395) (w 386385 10 1299) (w 386384 10 1298);
  Way 37 (w 340840 802 367) (w 340838 802 82) (w 340837 801 638) (w 386388 10 1302) (w 386386 10 1300);
  Way 36 (w 340843 801 490) (w 340842 801 441) (w 340841 801 391) (w 386390 10 1304) (w 386389 10 1303);
  Way 35 (w 340846 801 374) (w 340845 801 357) (w 340844 801 214) (w 386392 10 1306) (w 386391 10 1305);
  Way 34 (w 340849 801 8) (w 340848 800 996) (w 340847 800 791) (w 386394 10 1308) (w 386393 10 1307);
  Way 33 (w 340853 800 586) (w 340852 800 381) (w 340850 800 175) (w 386396 10 1310) (w 386395 10 1309);
  Way 32 (w 340856 799 158) (w 340855 798 57) (w 340854 797 817) (w 386398 10 1312) (w 386397 10 1311);
  Way 31 (w 340859 797 708) (w 340858 797 664) (w 340857 797 493) (w 386400 10 1314) (w 386399 10 1313);
  Way 30 (w 340862 797 258) (w 340861 796 697) (w 340860 796 290) (w 386402 10 1316) (w 386401 10 1315);
  Way 29 (w 340866 795 483) (w 340865 795 203) (w 340864 795 51) (w 386405 10 1319) (w 386404 10 1318);
  Way 28 (w 340869 794 878) (w 340868 794 855) (w 340867 794 804) (w 386407 10 1321) (w 386406 10 1320);
  Way 27 (w 340873 794 753) (w 340871 794 735) (w 340870 794 717) (w 386410 10 1324) (w 386408 10 1322);
  Way 26 (w 340876 794 699) (w 340875 794 485) (w 340874 794 264) (w 386412 10 1326) (w 386411 10 1325);
  Way 25 (w 340879 793 938) (w 340878 793 726) (w 340877 793 578) (w 386414 10 1328) (w 386413 10 1327);
  Way 24 (w 340884 792 1032) (w 340883 792 493) (w 340882 791 513) (w 386417 10 1331) (w 386416 10 1330);
  Way 23 (w 340887 789 241) (w 340886 788 200) (w 340885 788 17) (w 386419 10 1333) (w 386418 10 1332);
  Way 22 (w 340890 787 916) (w 340889 787 869) (w 340888 787 824) (w 386421 10 1335) (w 386420 10 1334);
  Way 21 (w 340893 787 799) (w 340892 787 770) (w 340891 787 746) (w 386423 10 1337) (w 386422 10 1336);
  Way 20 (w 340896 787 682) (w 340895 787 572) (w 340894 787 486) (w 386425 10 1339) (w 386424 10 1338);
  Way 19 (w 340899 787 369) (w 340898 787 238) (w 340897 787 195) (w 386427 10 1341) (w 386426 10 1340);
  Way 18 (w 340903 787 167) (w 340902 787 146) (w 340900 787 129) (w 386429 10 1343) (w 386428 10 1342);
  Way 17 (w 340906 787 112) (w 340905 787 93) (w 340904 787 74) (w 386431 10 1345) (w 386430 10 1344);
  Way 16 (w 340909 787 54) (w 340908 787 33) (w 340907 787 12) (w 386433 10 1347) (w 386432 10 1346);
  Way 15 (w 340913 786 256) (w 340912 786 220) (w 340911 786 199) (w 386436 10 1350) (w 386435 10 1349);
  Way 14 (w 340916 786 173) (w 340915 786 153) (w 340914 786 133) (w 386438 10 1352) (w 386437 10 1351);
  Way 13 (w 340920 786 110) (w 340919 786 87) (w 340917 786 60) (w 386441 10 1355) (w 386440 10 1354);
  Way 12 (w 340923 786 32) (w 340922 786 7) (w 340921 784 266) (w 386443 10 1357) (w 386442 10 1356);
  Way 11 (w 340926 784 236) (w 340925 784 50) (w 340924 783 178) (w 386445 10 1359) (w 386444 10 1358);
  Way 10 (w 340929 783 30) (w 340928 782 759) (w 340927 782 611) (w 386447 10 1361) (w 386446 10 1360);
  Way 9 (w 340933 782 462) (w 340932 782 182) (w 340931 781 1030) (w 386449 10 1363) (w 386448 10 1362);
  Way 8 (w 340936 781 735) (w 340935 781 328) (w 340934 780 475) (w 386451 10 1365) (w 386450 10 1364);
  Way 7 (w 340940 780 66) (w 340938 779 753) (w 340937 779 273) (w 386454 10 1368) (w 386452 10 1366);
  Way 6 (w 340943 778 755) (w 340942 777 688) (w 340941 777 15) (w 386456 10 1370) (w 386455 10 1369);
  Way 5 (w 340946 775 742) (w 340945 774 50) (w 340944 767 889) (w 386458 10 1372) (w 386457 10 1371);
  Way 4 (w 340949 766 604) (w 340948 766 9) (w 340947 765 203) (w 386460 10 1374) (w 386459 10 1373);
  Way 3 (w 340953 763 281) (w 340952 761 74) (w 340950 754 167) (w 386463 10 1377) (w 386462 10 1376);
  Way 2 (w 340956 750 24) (w 340955 744 537) (w 340954 743 264) (w 386465 10 1379) (w 386464 10 1378);
  Way 1 (w 340959 651 2) (w 340958 649 825) (w 340957 649 224) (w 386467 10 1381) (w 386466 10 1380);
  Way 0 (w 340962 648 147) (w 340961 643 815) (w 340960 580 64) (w 386469 10 1383) (w 386468 10 1382)])].
Definition pages := map Z.to_nat [565;577;580;642;643;648;649;651;743;744;750;754;761;763;765;766;767;774;775;777;778;779;780;781;782;783;784;786;787;788;789;791;792;793;794;795;796;797;798;799;800;801;802;803;804;805;806;807;808;809;810;811;812;814;815;816;817].
Definition checked f g (r:PtwDport.port*link*list way) :=
 valid f g (fst (fst r)) (snd (fst r)) (snd r).
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
  assert (C:forallb (checked (cache cells pages) (cache inputs [9;10]%nat)) table=true)
    by (vm_compute;reflexivity).
  intro E. rewrite <- (restore pages [9;10]%nat).
  exact (proj1 (forallb_forall _ _) C _ E).
Qed.
End PtwDCachePort0.
