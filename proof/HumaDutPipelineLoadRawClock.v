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
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
From Huma Require Import HumaDutPipelineLoadExpand HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutStqPack.
From Huma Require Import HumaDutPipelineLoadCachePins HumaDutLdOwnerRead HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutCapture HumaDutExMulCapture HumaDutPipelineLoadCache
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExLoadQueue
 HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineLoadWordBank
 HumaDutResultCheck HumaDutPtwNextDrobStep.
From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins.
Module PipelineLoadRawClock.
Import NpcBankCheck ReadZero.
Record pins:= R { saved:link; latch:link; clear:link; aux:link; idle:link; preload:link; enable:link }.
Local Definition loc (k p n:Z):= L k (Z.to_nat p) (Z.to_nat n).
Definition nodes:=[
R (loc 232812 846 846) (loc 323590 837 603) (loc 175095 779 548) (loc 323567 837 228) (loc 379583 7 1237) (loc 323555 836 642) (loc 325543 836 149);
 R (loc 232834 846 868) (loc 318037 837 598) (loc 175123 779 550) (loc 318007 837 222) (loc 377954 6 1896) (loc 317996 836 635) (loc 320041 836 143);
 R (loc 232856 846 890) (loc 312298 837 593) (loc 175152 779 552) (loc 312268 837 216) (loc 376220 6 162) (loc 312257 836 628) (loc 314369 836 137);
 R (loc 232878 846 912) (loc 306740 837 588) (loc 175178 779 554) (loc 306712 837 210) (loc 374550 5 781) (loc 306701 836 621) (loc 308632 836 131);
 R (loc 232900 846 934) (loc 301350 837 583) (loc 175207 779 556) (loc 301321 837 204) (loc 372932 4 1451) (loc 301310 836 614) (loc 303134 836 125);
 R (loc 232922 846 956) (loc 295946 837 578) (loc 175233 779 558) (loc 295916 837 198) (loc 371305 3 2133) (loc 295905 836 607) (loc 297730 836 119);
 R (loc 232932 846 966) (loc 290626 837 573) (loc 175262 779 560) (loc 290597 837 192) (loc 371066 3 1894) (loc 290586 836 600) (loc 292397 836 113);
 R (loc 232934 846 968) (loc 285142 837 568) (loc 175289 779 562) (loc 285112 837 186) (loc 369285 3 113) (loc 285101 836 593) (loc 286978 836 107);
 R (loc 232936 846 970) (loc 281028 837 563) (loc 175318 779 564) (loc 281025 837 180) (loc 367540 2 667) (loc 281024 836 586) (loc 281959 836 101);
 R (loc 232938 846 972) (loc 277736 837 558) (loc 175346 779 566) (loc 277707 837 174) (loc 366647 1 2043) (loc 277697 836 579) (loc 279296 836 95);
 R (loc 232814 846 848) (loc 272406 837 548) (loc 175374 779 568) (loc 272379 837 162) (loc 365414 1 810) (loc 272368 836 565) (loc 274053 836 83);
 R (loc 232816 846 850) (loc 358303 837 543) (loc 175402 779 570) (loc 358290 837 156) (loc 394166 13 2301) (loc 358278 836 558) (loc 359697 836 77);
 R (loc 232818 846 852) (loc 353893 837 538) (loc 175429 779 572) (loc 353870 837 150) (loc 392213 13 348) (loc 353869 836 551) (loc 355378 836 71);
 R (loc 232820 846 854) (loc 349479 837 533) (loc 175458 779 574) (loc 349477 837 144) (loc 390297 12 739) (loc 349473 836 544) (loc 350953 836 65);
 R (loc 232822 846 856) (loc 345097 837 528) (loc 175486 779 576) (loc 345073 837 138) (loc 388362 11 1112) (loc 345070 836 537) (loc 346530 836 59);
 R (loc 232824 846 858) (loc 336999 837 523) (loc 175513 779 578) (loc 336699 837 132) (loc 384236 9 1372) (loc 336589 836 530) (loc 342127 836 53);
 R (loc 232826 846 860) (loc 284019 837 518) (loc 175540 779 580) (loc 283794 837 126) (loc 368519 2 1646) (loc 283736 836 523) (loc 301520 836 47);
 R (loc 232828 846 862) (loc 335294 837 513) (loc 175567 779 582) (loc 335292 837 120) (loc 383575 9 711) (loc 335290 836 516) (loc 345211 836 41);
 R (loc 232830 846 864) (loc 334838 837 508) (loc 175598 779 584) (loc 334834 837 114) (loc 383385 9 521) (loc 334833 836 509) (loc 335023 836 35);
 R (loc 232832 846 866) (loc 333928 837 503) (loc 175628 779 586) (loc 333926 837 108) (loc 383063 9 199) (loc 333925 836 502) (loc 334568 836 29);
 R (loc 232836 846 870) (loc 333581 837 493) (loc 175656 779 588) (loc 333579 837 96) (loc 382866 9 2) (loc 333578 836 488) (loc 333654 836 17);
 R (loc 232838 846 872) (loc 333539 837 488) (loc 175684 779 590) (loc 333537 837 90) (loc 382855 8 2259) (loc 333536 836 481) (loc 333543 836 11);
 R (loc 232840 846 874) (loc 333499 837 483) (loc 175711 779 592) (loc 333497 837 84) (loc 382845 8 2249) (loc 333496 836 474) (loc 333500 836 5);
 R (loc 232842 846 876) (loc 333457 837 478) (loc 175738 779 594) (loc 333455 837 78) (loc 382834 8 2238) (loc 333454 836 467) (loc 333458 835 911);
 R (loc 232844 846 878) (loc 332988 837 473) (loc 175769 779 596) (loc 332986 837 72) (loc 382639 8 2043) (loc 332985 836 460) (loc 332989 835 905);
 R (loc 232846 846 880) (loc 332946 837 468) (loc 175799 779 598) (loc 332944 837 66) (loc 382628 8 2032) (loc 332943 836 453) (loc 332947 835 899);
 R (loc 232848 846 882) (loc 332903 837 463) (loc 175827 779 600) (loc 332901 837 60) (loc 382617 8 2021) (loc 332900 836 446) (loc 332907 835 893);
 R (loc 232850 846 884) (loc 332864 837 458) (loc 175854 779 602) (loc 332862 837 54) (loc 382607 8 2011) (loc 332861 836 439) (loc 332865 835 887);
 R (loc 232852 846 886) (loc 332796 837 453) (loc 175882 779 604) (loc 332794 837 48) (loc 382596 8 2000) (loc 332793 836 432) (loc 332823 835 881);
 R (loc 232854 846 888) (loc 332561 837 448) (loc 175908 779 606) (loc 332558 837 42) (loc 382455 8 1859) (loc 332557 836 425) (loc 332658 835 875);
 R (loc 232858 846 892) (loc 332338 837 438) (loc 175940 779 608) (loc 332335 837 30) (loc 382326 8 1730) (loc 332334 836 411) (loc 332424 835 863);
 R (loc 232860 846 894) (loc 332191 837 433) (loc 175971 779 610) (loc 332188 837 24) (loc 382300 8 1704) (loc 332187 836 404) (loc 332287 835 857);
 R (loc 232862 846 896) (loc 332143 837 428) (loc 175997 779 612) (loc 332141 837 18) (loc 382289 8 1693) (loc 332140 836 397) (loc 332145 835 851);
 R (loc 232864 846 898) (loc 332096 837 423) (loc 176025 779 614) (loc 332093 837 12) (loc 382273 8 1677) (loc 332092 836 390) (loc 332100 835 845);
 R (loc 232866 846 900) (loc 332051 837 418) (loc 176052 779 616) (loc 332049 837 6) (loc 382259 8 1663) (loc 332048 836 383) (loc 332052 835 839);
 R (loc 232868 846 902) (loc 332003 837 413) (loc 176079 779 618) (loc 332001 837 0) (loc 382243 8 1647) (loc 331999 836 376) (loc 332004 835 833);
 R (loc 232870 846 904) (loc 331905 837 408) (loc 176110 779 620) (loc 331902 836 842) (loc 382227 8 1631) (loc 331901 836 369) (loc 331906 835 827);
 R (loc 232872 846 906) (loc 331856 837 403) (loc 176140 779 622) (loc 331854 836 836) (loc 382214 8 1618) (loc 331853 836 362) (loc 331858 835 821);
 R (loc 232874 846 908) (loc 331803 837 398) (loc 176166 779 624) (loc 331801 836 830) (loc 382200 8 1604) (loc 331800 836 355) (loc 331805 835 815);
 R (loc 232876 846 910) (loc 331758 837 393) (loc 176193 779 626) (loc 331756 836 824) (loc 382187 8 1591) (loc 331755 836 348) (loc 331763 835 809);
 R (loc 232880 846 914) (loc 331713 837 383) (loc 176221 779 628) (loc 331711 836 812) (loc 382174 8 1578) (loc 331710 836 334) (loc 331714 835 797);
 R (loc 232882 846 916) (loc 331666 837 378) (loc 176249 779 630) (loc 331664 836 806) (loc 382161 8 1565) (loc 331663 836 327) (loc 331668 835 791);
 R (loc 232884 846 918) (loc 331621 837 373) (loc 176280 779 632) (loc 331619 836 800) (loc 382148 8 1552) (loc 331618 836 320) (loc 331625 835 785);
 R (loc 232886 846 920) (loc 331578 837 358) (loc 176309 779 634) (loc 331575 836 782) (loc 382134 8 1538) (loc 331574 836 299) (loc 331579 835 767);
 R (loc 232888 846 922) (loc 331533 837 348) (loc 176337 779 636) (loc 331531 836 770) (loc 382122 8 1526) (loc 331530 836 285) (loc 331534 835 755);
 R (loc 232890 846 924) (loc 331488 837 343) (loc 176365 779 638) (loc 331486 836 764) (loc 382108 8 1512) (loc 331485 836 278) (loc 331493 835 749);
 R (loc 232892 846 926) (loc 331447 837 338) (loc 176392 779 640) (loc 331445 836 758) (loc 382097 8 1501) (loc 331444 836 271) (loc 331448 835 743);
 R (loc 232894 846 928) (loc 331087 837 333) (loc 176421 779 642) (loc 331085 836 752) (loc 381947 8 1351) (loc 331084 836 264) (loc 331217 835 737);
 R (loc 232896 846 930) (loc 331038 837 328) (loc 176452 779 644) (loc 331036 836 746) (loc 381932 8 1336) (loc 331035 836 257) (loc 331045 835 731);
 R (loc 232898 846 932) (loc 330995 837 323) (loc 176479 779 646) (loc 330993 836 740) (loc 381919 8 1323) (loc 330992 836 250) (loc 330996 835 725);
 R (loc 232902 846 936) (loc 330949 837 313) (loc 176507 779 648) (loc 330946 836 728) (loc 381905 8 1309) (loc 330945 836 236) (loc 330950 835 713);
 R (loc 232904 846 938) (loc 330871 837 308) (loc 176536 779 650) (loc 330868 836 722) (loc 381876 8 1280) (loc 330867 836 229) (loc 330872 835 707);
 R (loc 232906 846 940) (loc 330821 837 303) (loc 176562 779 652) (loc 330818 836 716) (loc 381863 8 1267) (loc 330817 836 222) (loc 330825 835 701);
 R (loc 232908 846 942) (loc 330746 837 298) (loc 176592 779 654) (loc 330743 836 710) (loc 381846 8 1250) (loc 330742 836 215) (loc 330747 835 695);
 R (loc 232910 846 944) (loc 330673 837 293) (loc 176623 779 656) (loc 330670 836 704) (loc 381828 8 1232) (loc 330669 836 208) (loc 330703 835 689);
 R (loc 232912 846 946) (loc 330628 837 616) (loc 176649 779 658) (loc 330625 837 242) (loc 381816 8 1220) (loc 330624 836 653) (loc 330630 836 155);
 R (loc 232914 846 948) (loc 330530 837 553) (loc 176678 779 660) (loc 330527 837 168) (loc 381803 8 1207) (loc 330526 836 572) (loc 330532 836 89);
 R (loc 232916 846 950) (loc 330421 837 498) (loc 176706 779 662) (loc 330419 837 102) (loc 381781 8 1185) (loc 330418 836 495) (loc 330422 836 23);
 R (loc 232918 846 952) (loc 330378 837 443) (loc 176733 779 664) (loc 330376 837 36) (loc 381771 8 1175) (loc 330375 836 418) (loc 330380 835 869);
 R (loc 232920 846 954) (loc 330326 837 388) (loc 176763 779 666) (loc 330324 836 818) (loc 381759 8 1163) (loc 330322 836 341) (loc 330327 835 803);
 R (loc 232924 846 958) (loc 330142 837 318) (loc 176794 779 668) (loc 330140 836 734) (loc 381749 8 1153) (loc 330139 836 243) (loc 330143 835 719);
 R (loc 232926 846 960) (loc 329712 837 353) (loc 176820 779 670) (loc 329710 836 776) (loc 381482 8 886) (loc 329709 836 292) (loc 330101 835 761);
 R (loc 232928 846 962) (loc 329667 837 368) (loc 176848 779 672) (loc 329665 836 794) (loc 381472 8 876) (loc 329664 836 313) (loc 329670 835 779);
 R (loc 232930 846 964) (loc 329624 837 363) (loc 176882 779 674) (loc 329622 836 788) (loc 381462 8 866) (loc 329621 836 306) (loc 329625 835 773)].
Definition row q:=nth (Z.to_nat q) nodes (R (loc 0 0 0) (loc 0 0 0) (loc 0 0 0) (loc 0 0 0) (loc 0 0 0) (loc 0 0 0) (loc 0 0 0)).
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) [779;835;836;837;846]%nat) (seq 0 857).
Definition latch_b (f:ResultCheck.lookup_fn) r :=
 match f (ReadZero.page (saved r)) (ReadZero.idx (saved r)) with
 | Some (RV.Eqn j u true None e) =>
    (j=?id (saved r)) && (u=?32) && ResultCheck.same e (RV.resize 32 (op (latch r)))
 | _ => false end.
Definition test_with (probe:link->bool) f n:=let q:=Z.of_nat n in let r:=row q in
 widthb f (clear r) 1 && widthb f (enable r) 1 &&
 widthb f (PipelineLoadWordPins.outp (PipelineLoadWordPins.row q)) 32 &&
 widthb f (saved r) 32 && probe (idle r) &&
 drive f (preload r) 32 (VExprCond (op (enable r)) (op (PipelineLoadWordPins.outp (PipelineLoadWordPins.row q))) (op (saved r))) &&
 drive f (aux r) 32 (VExprCond (op (clear r)) (op (idle r)) (op (preload r))) &&
 drive f (latch r) 32 (VExprCond (op (clear r)) (RV.lit 32 0) (op (aux r))) &&
 latch_b f r.
Definition test := Eval cbv beta delta [test_with] in test_with inputb.
Local Lemma computed:let c:=ResultCheck.decode NpcDeepLdIqLsuDataPins.input_mask inputs in
 let f:=ResultCheck.cache mask in
 forallb (test_with (NpcDeepLdIqLsuDataPins.byinput c) f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked:forallb (test (ResultCheck.cache mask)) (seq 0 64)=true.
Proof.
 apply forallb_forall. intros n H.
 pose proof (proj1 (forallb_forall _ _) computed n H) as X.
 unfold test_with in X. rewrite NpcDeepLdIqLsuDataPins.byinput_ok in X. exact X.
Qed.
End PipelineLoadRawClock.
