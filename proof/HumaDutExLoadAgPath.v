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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgPins.
Import ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutArbBus HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutExLoadAgCheck.
Module ExLoadAgPath.
Import ExLoadAgCheck.
Definition point k p n := Pin k (Z.to_nat p) (Z.to_nat n).
Import ArbBus.
Record source := Source { fields:bus; rob:pin; epoch_in:pin; fun_in:pin }.
Definition agwire (p:pin) n := Wire n (Tap (id p) n None (pg p) (ix p)).
Definition src0 := Source (Cat (Cat (agwire (point 53001 296 106) 1) (agwire (point 236400 849 428) 6)) (Cat (Cat (Cat (agwire (point 236404 849 432) 7) (agwire (point 236403 849 431) 1)) (Cat (agwire (point 56584 8 12) 32) (agwire (point 236387 849 415) 7))) (Cat (Cat (agwire (point 236395 849 423) 3) (agwire (point 236411 849 439) 6)) (Cat (agwire (point 236410 849 438) 1) (agwire (point 94067 31 36) 1))))) (point 236404 849 432) (point 236403 849 431) (point 236395 849 423).
Definition src1 := Source (Cat (Cat (agwire (point 52981 296 105) 1) (agwire (point 236371 849 399) 6)) (Cat (Cat (Cat (agwire (point 236375 849 403) 7) (agwire (point 236374 849 402) 1)) (Cat (agwire (point 56582 7 1166) 32) (agwire (point 236358 849 386) 7))) (Cat (Cat (agwire (point 236366 849 394) 3) (agwire (point 236382 849 410) 6)) (Cat (agwire (point 236381 849 409) 1) (agwire (point 94065 31 35) 1))))) (point 236375 849 403) (point 236374 849 402) (point 236366 849 394).
Definition src2 := Source (Cat (Cat (agwire (point 52961 296 104) 1) (agwire (point 236342 849 370) 6)) (Cat (Cat (Cat (agwire (point 236346 849 374) 7) (agwire (point 236345 849 373) 1)) (Cat (agwire (point 56581 7 972) 32) (agwire (point 236329 849 357) 7))) (Cat (Cat (agwire (point 236337 849 365) 3) (agwire (point 236353 849 381) 6)) (Cat (agwire (point 236352 849 380) 1) (agwire (point 94063 31 34) 1))))) (point 236346 849 374) (point 236345 849 373) (point 236337 849 365).
Definition src3 := Source (Cat (Cat (agwire (point 52940 296 103) 1) (agwire (point 236313 849 341) 6)) (Cat (Cat (Cat (agwire (point 236317 849 345) 7) (agwire (point 236316 849 344) 1)) (Cat (agwire (point 56579 7 778) 32) (agwire (point 236300 849 328) 7))) (Cat (Cat (agwire (point 236308 849 336) 3) (agwire (point 236324 849 352) 6)) (Cat (agwire (point 236323 849 351) 1) (agwire (point 94061 31 33) 1))))) (point 236317 849 345) (point 236316 849 344) (point 236308 849 336).

Record stage := S0 { outp:pin; hit:pin; partial:pin; eqepoch:pin; active:pin; eqtag:pin }.
Record taps := T0 { s0:stage; s1:stage; s2:stage; s3:stage }.
Definition rows := [
T0 (S0 (point 358791 324 68) (point 129635 305 190) (point 129633 301 472) (point 129634 8 141) (point 129631 297 135) (point 129632 8 13)) (S0 (point 358792 320 82) (point 129629 305 117) (point 129626 301 399) (point 129627 7 1295) (point 129624 297 68) (point 129625 7 1167)) (S0 (point 358793 312 159) (point 129622 305 44) (point 129620 301 326) (point 129621 7 1101) (point 129617 297 1) (point 129619 7 973)) (S0 (point 358794 307 231) (point 129615 304 372) (point 129613 301 253) (point 129614 7 907) (point 129611 296 959) (point 129612 7 779));
T0 (S0 (point 358348 324 69) (point 130059 305 191) (point 130057 301 473) (point 130058 8 142) (point 130055 297 136) (point 130056 8 14)) (S0 (point 358349 320 83) (point 130053 305 118) (point 130051 301 400) (point 130052 7 1296) (point 130048 297 69) (point 130050 7 1168)) (S0 (point 358350 312 160) (point 130046 305 45) (point 130044 301 327) (point 130045 7 1102) (point 130042 297 2) (point 130043 7 974)) (S0 (point 358353 307 232) (point 130039 304 373) (point 130037 301 254) (point 130038 7 908) (point 130035 296 960) (point 130036 7 780));
T0 (S0 (point 357910 324 70) (point 130468 305 192) (point 130466 301 474) (point 130467 8 143) (point 130463 297 137) (point 130465 8 15)) (S0 (point 357911 320 84) (point 130461 305 119) (point 130459 301 401) (point 130460 7 1297) (point 130457 297 70) (point 130458 7 1169)) (S0 (point 357912 312 161) (point 130454 305 46) (point 130452 301 328) (point 130453 7 1103) (point 130450 297 3) (point 130451 7 975)) (S0 (point 357913 307 233) (point 130448 304 374) (point 130446 301 255) (point 130447 7 909) (point 130443 296 961) (point 130444 7 781));
T0 (S0 (point 357495 324 71) (point 130881 305 193) (point 130879 301 475) (point 130880 8 144) (point 130877 297 138) (point 130878 8 16)) (S0 (point 357496 320 85) (point 130875 305 120) (point 130873 301 402) (point 130874 7 1298) (point 130871 297 71) (point 130872 7 1170)) (S0 (point 357497 312 162) (point 130869 305 47) (point 130867 301 329) (point 130868 7 1104) (point 130865 297 4) (point 130866 7 976)) (S0 (point 357498 307 234) (point 130863 304 375) (point 130861 301 256) (point 130862 7 910) (point 130859 296 962) (point 130860 7 782));
T0 (S0 (point 357070 324 72) (point 131290 305 194) (point 131288 301 476) (point 131289 8 145) (point 131286 297 139) (point 131287 8 17)) (S0 (point 357071 320 86) (point 131284 305 121) (point 131282 301 403) (point 131283 7 1299) (point 131280 297 72) (point 131281 7 1171)) (S0 (point 357072 312 163) (point 131278 305 48) (point 131276 301 330) (point 131277 7 1105) (point 131274 297 5) (point 131275 7 977)) (S0 (point 357073 307 235) (point 131271 304 376) (point 131269 301 257) (point 131270 7 911) (point 131267 296 963) (point 131268 7 783));
T0 (S0 (point 356652 324 73) (point 131673 305 195) (point 131671 301 477) (point 131672 8 146) (point 131668 297 140) (point 131669 8 18)) (S0 (point 356653 320 87) (point 131666 305 122) (point 131664 301 404) (point 131665 7 1300) (point 131662 297 73) (point 131663 7 1172)) (S0 (point 356654 312 164) (point 131659 305 49) (point 131657 301 331) (point 131658 7 1106) (point 131655 297 6) (point 131656 7 978)) (S0 (point 356655 307 236) (point 131653 304 377) (point 131650 301 258) (point 131652 7 912) (point 131648 296 964) (point 131649 7 784));
T0 (S0 (point 356194 324 74) (point 132109 305 196) (point 132107 301 478) (point 132108 8 147) (point 132105 297 141) (point 132106 8 19)) (S0 (point 356195 320 88) (point 132102 305 123) (point 132100 301 405) (point 132101 7 1301) (point 132098 297 74) (point 132099 7 1173)) (S0 (point 356196 312 165) (point 132096 305 50) (point 132093 301 332) (point 132095 7 1107) (point 132091 297 7) (point 132092 7 979)) (S0 (point 356197 307 237) (point 132089 304 378) (point 132087 301 259) (point 132088 7 913) (point 132085 296 965) (point 132086 7 785));
T0 (S0 (point 355746 324 75) (point 132500 305 197) (point 132498 301 479) (point 132499 8 148) (point 132496 297 142) (point 132497 8 20)) (S0 (point 355747 320 89) (point 132494 305 124) (point 132492 301 406) (point 132493 7 1302) (point 132490 297 75) (point 132491 7 1174)) (S0 (point 355748 312 166) (point 132488 305 51) (point 132486 301 333) (point 132487 7 1108) (point 132484 297 8) (point 132485 7 980)) (S0 (point 355749 307 238) (point 132482 304 379) (point 132480 301 260) (point 132481 7 914) (point 132478 296 966) (point 132479 7 786));
T0 (S0 (point 355295 324 76) (point 132861 305 198) (point 132858 301 480) (point 132860 8 149) (point 132856 297 143) (point 132857 8 21)) (S0 (point 355296 320 90) (point 132854 305 125) (point 132852 301 407) (point 132853 7 1303) (point 132850 297 76) (point 132851 7 1175)) (S0 (point 355297 312 167) (point 132848 305 52) (point 132846 301 334) (point 132847 7 1109) (point 132844 297 9) (point 132845 7 981)) (S0 (point 355298 307 239) (point 132842 304 380) (point 132839 301 261) (point 132840 7 915) (point 132837 296 967) (point 132838 7 787));
T0 (S0 (point 354840 324 77) (point 133258 305 199) (point 133256 301 481) (point 133257 8 150) (point 133254 297 144) (point 133255 8 22)) (S0 (point 354841 320 91) (point 133251 305 126) (point 133249 301 408) (point 133250 7 1304) (point 133247 297 77) (point 133248 7 1176)) (S0 (point 354842 312 168) (point 133245 305 53) (point 133243 301 335) (point 133244 7 1110) (point 133241 297 10) (point 133242 7 982)) (S0 (point 354843 307 240) (point 133239 304 381) (point 133237 301 262) (point 133238 7 916) (point 133235 296 968) (point 133236 7 788));
T0 (S0 (point 354391 324 78) (point 133648 305 200) (point 133646 301 482) (point 133647 8 151) (point 133644 297 145) (point 133645 8 23)) (S0 (point 354392 320 92) (point 133642 305 127) (point 133640 301 409) (point 133641 7 1305) (point 133638 297 78) (point 133639 7 1177)) (S0 (point 354393 312 169) (point 133636 305 54) (point 133634 301 336) (point 133635 7 1111) (point 133632 297 11) (point 133633 7 983)) (S0 (point 354394 307 241) (point 133630 304 382) (point 133628 301 263) (point 133629 7 917) (point 133626 296 969) (point 133627 7 789));
T0 (S0 (point 353975 324 79) (point 134063 305 201) (point 134060 301 483) (point 134061 8 152) (point 134058 297 146) (point 134059 8 24)) (S0 (point 353976 320 93) (point 134056 305 128) (point 134054 301 410) (point 134055 7 1306) (point 134051 297 79) (point 134053 7 1178)) (S0 (point 353977 312 170) (point 134049 305 55) (point 134047 301 337) (point 134048 7 1112) (point 134045 297 12) (point 134046 7 984)) (S0 (point 353978 307 242) (point 134042 304 383) (point 134040 301 264) (point 134041 7 918) (point 134038 296 970) (point 134039 7 790));
T0 (S0 (point 353538 324 80) (point 134499 305 202) (point 134497 301 484) (point 134498 8 153) (point 134494 297 147) (point 134496 8 25)) (S0 (point 353539 320 94) (point 134492 305 129) (point 134490 301 411) (point 134491 7 1307) (point 134488 297 80) (point 134489 7 1179)) (S0 (point 353540 312 171) (point 134485 305 56) (point 134483 301 338) (point 134484 7 1113) (point 134481 297 13) (point 134482 7 985)) (S0 (point 353541 307 243) (point 134479 304 384) (point 134477 301 265) (point 134478 7 919) (point 134474 296 971) (point 134475 7 791));
T0 (S0 (point 353134 324 81) (point 134914 305 203) (point 134912 301 485) (point 134913 8 154) (point 134910 297 148) (point 134911 8 26)) (S0 (point 353135 320 95) (point 134908 305 130) (point 134906 301 412) (point 134907 7 1308) (point 134904 297 81) (point 134905 7 1180)) (S0 (point 353136 312 172) (point 134902 305 57) (point 134900 301 339) (point 134901 7 1114) (point 134898 297 14) (point 134899 7 986)) (S0 (point 353137 307 244) (point 134896 304 385) (point 134894 301 266) (point 134895 7 920) (point 134892 296 972) (point 134893 7 792));
T0 (S0 (point 352700 324 82) (point 135308 305 204) (point 135306 301 486) (point 135307 8 155) (point 135304 297 149) (point 135305 8 27)) (S0 (point 352701 320 96) (point 135302 305 131) (point 135300 301 413) (point 135301 7 1309) (point 135298 297 82) (point 135299 7 1181)) (S0 (point 352702 312 173) (point 135296 305 58) (point 135294 301 340) (point 135295 7 1115) (point 135292 297 15) (point 135293 7 987)) (S0 (point 352703 307 245) (point 135290 304 386) (point 135288 301 267) (point 135289 7 921) (point 135286 296 973) (point 135287 7 793));
T0 (S0 (point 352283 324 83) (point 135704 305 205) (point 135702 301 487) (point 135703 8 156) (point 135699 297 150) (point 135700 8 28)) (S0 (point 352284 320 97) (point 135697 305 132) (point 135695 301 414) (point 135696 7 1310) (point 135693 297 83) (point 135694 7 1182)) (S0 (point 352286 312 174) (point 135691 305 59) (point 135689 301 341) (point 135690 7 1116) (point 135687 297 16) (point 135688 7 988)) (S0 (point 352287 307 246) (point 135685 304 387) (point 135682 301 268) (point 135684 7 922) (point 135680 296 974) (point 135681 7 794));
T0 (S0 (point 351832 324 84) (point 136100 305 206) (point 136098 301 488) (point 136099 8 157) (point 136096 297 151) (point 136097 8 29)) (S0 (point 351834 320 98) (point 136094 305 133) (point 136092 301 415) (point 136093 7 1311) (point 136090 297 84) (point 136091 7 1183)) (S0 (point 351835 312 175) (point 136088 305 60) (point 136085 301 342) (point 136087 7 1117) (point 136083 297 17) (point 136084 7 989)) (S0 (point 351836 307 247) (point 136081 304 388) (point 136079 301 269) (point 136080 7 923) (point 136077 296 975) (point 136078 7 795));
T0 (S0 (point 351382 324 85) (point 136497 305 207) (point 136495 301 489) (point 136496 8 158) (point 136493 297 152) (point 136494 8 30)) (S0 (point 351383 320 99) (point 136491 305 134) (point 136488 301 416) (point 136490 7 1312) (point 136486 297 85) (point 136487 7 1184)) (S0 (point 351384 312 176) (point 136484 305 61) (point 136482 301 343) (point 136483 7 1118) (point 136480 297 18) (point 136481 7 990)) (S0 (point 351385 307 248) (point 136477 304 389) (point 136475 301 270) (point 136476 7 924) (point 136473 296 976) (point 136474 7 796));
T0 (S0 (point 350937 324 86) (point 136935 305 208) (point 136932 301 490) (point 136934 8 159) (point 136930 297 153) (point 136931 8 31)) (S0 (point 350938 320 100) (point 136928 305 135) (point 136926 301 417) (point 136927 7 1313) (point 136924 297 86) (point 136925 7 1185)) (S0 (point 350939 312 177) (point 136921 305 62) (point 136919 301 344) (point 136920 7 1119) (point 136917 297 19) (point 136918 7 991)) (S0 (point 350940 307 249) (point 136915 304 390) (point 136912 301 271) (point 136913 7 925) (point 136910 296 977) (point 136911 7 797));
T0 (S0 (point 350477 324 87) (point 137367 305 209) (point 137365 301 491) (point 137366 8 160) (point 137363 297 154) (point 137364 8 32)) (S0 (point 350478 320 101) (point 137361 305 136) (point 137359 301 418) (point 137360 7 1314) (point 137357 297 87) (point 137358 7 1186)) (S0 (point 350479 312 178) (point 137355 305 63) (point 137353 301 345) (point 137354 7 1120) (point 137351 297 20) (point 137352 7 992)) (S0 (point 350480 307 250) (point 137349 304 391) (point 137347 301 272) (point 137348 7 926) (point 137344 296 978) (point 137346 7 798));
T0 (S0 (point 350028 324 88) (point 137761 305 210) (point 137759 301 492) (point 137760 8 161) (point 137757 297 155) (point 137758 8 33)) (S0 (point 350030 320 102) (point 137755 305 137) (point 137753 301 419) (point 137754 7 1315) (point 137751 297 88) (point 137752 7 1187)) (S0 (point 350031 312 179) (point 137749 305 64) (point 137747 301 346) (point 137748 7 1121) (point 137745 297 21) (point 137746 7 993)) (S0 (point 350032 307 251) (point 137743 304 392) (point 137741 301 273) (point 137742 7 927) (point 137739 296 979) (point 137740 7 799));
T0 (S0 (point 349585 324 89) (point 138146 305 211) (point 138143 301 493) (point 138144 8 162) (point 138141 297 156) (point 138142 8 34)) (S0 (point 349586 320 103) (point 138139 305 138) (point 138137 301 420) (point 138138 7 1316) (point 138135 297 89) (point 138136 7 1188)) (S0 (point 349587 312 180) (point 138133 305 65) (point 138131 301 347) (point 138132 7 1122) (point 138129 297 22) (point 138130 7 994)) (S0 (point 349588 307 252) (point 138126 304 393) (point 138124 301 274) (point 138125 7 928) (point 138122 296 980) (point 138123 7 800));
T0 (S0 (point 349148 324 90) (point 138548 305 212) (point 138546 301 494) (point 138547 8 163) (point 138544 297 157) (point 138545 8 35)) (S0 (point 349149 320 104) (point 138542 305 139) (point 138540 301 421) (point 138541 7 1317) (point 138538 297 90) (point 138539 7 1189)) (S0 (point 349151 312 181) (point 138536 305 66) (point 138534 301 348) (point 138535 7 1123) (point 138532 297 23) (point 138533 7 995)) (S0 (point 349152 307 253) (point 138530 304 394) (point 138528 301 275) (point 138529 7 929) (point 138525 296 981) (point 138526 7 801));
T0 (S0 (point 348736 324 91) (point 138933 305 213) (point 138931 301 495) (point 138932 8 164) (point 138929 297 158) (point 138930 8 36)) (S0 (point 348737 320 105) (point 138926 305 140) (point 138924 301 422) (point 138925 7 1318) (point 138922 297 91) (point 138923 7 1190)) (S0 (point 348738 312 182) (point 138920 305 67) (point 138918 301 349) (point 138919 7 1124) (point 138916 297 24) (point 138917 7 996)) (S0 (point 348739 307 254) (point 138914 304 395) (point 138912 301 276) (point 138913 7 930) (point 138910 296 982) (point 138911 7 802));
T0 (S0 (point 348328 324 92) (point 139369 305 214) (point 139367 301 496) (point 139368 8 165) (point 139365 297 159) (point 139366 8 37)) (S0 (point 348329 320 106) (point 139363 305 141) (point 139361 301 423) (point 139362 7 1319) (point 139358 297 92) (point 139359 7 1191)) (S0 (point 348330 312 183) (point 139356 305 68) (point 139354 301 350) (point 139355 7 1125) (point 139352 297 25) (point 139353 7 997)) (S0 (point 348331 307 255) (point 139349 304 396) (point 139347 301 277) (point 139348 7 931) (point 139345 296 983) (point 139346 7 803));
T0 (S0 (point 347924 324 93) (point 139803 305 215) (point 139801 301 497) (point 139802 8 166) (point 139798 297 160) (point 139799 8 38)) (S0 (point 347925 320 107) (point 139796 305 142) (point 139794 301 424) (point 139795 7 1320) (point 139792 297 93) (point 139793 7 1192)) (S0 (point 347926 312 184) (point 139789 305 69) (point 139787 301 351) (point 139788 7 1126) (point 139785 297 26) (point 139786 7 998)) (S0 (point 347927 307 256) (point 139783 304 397) (point 139781 301 278) (point 139782 7 932) (point 139779 296 984) (point 139780 7 804));
T0 (S0 (point 347469 324 94) (point 140210 305 216) (point 140208 301 498) (point 140209 8 167) (point 140206 297 161) (point 140207 8 39)) (S0 (point 347470 320 108) (point 140203 305 143) (point 140201 301 425) (point 140202 7 1321) (point 140199 297 94) (point 140200 7 1193)) (S0 (point 347471 312 185) (point 140197 305 70) (point 140194 301 352) (point 140196 7 1127) (point 140192 297 27) (point 140193 7 999)) (S0 (point 347473 307 257) (point 140190 304 398) (point 140188 301 279) (point 140189 7 933) (point 140186 296 985) (point 140187 7 805));
T0 (S0 (point 347020 324 95) (point 140590 305 217) (point 140588 301 499) (point 140589 8 168) (point 140586 297 162) (point 140587 8 40)) (S0 (point 347021 320 109) (point 140584 305 144) (point 140581 301 426) (point 140583 7 1322) (point 140579 297 95) (point 140580 7 1194)) (S0 (point 347022 312 186) (point 140577 305 71) (point 140575 301 353) (point 140576 7 1128) (point 140573 297 28) (point 140574 7 1000)) (S0 (point 347023 307 258) (point 140570 304 399) (point 140568 301 280) (point 140569 7 934) (point 140566 296 986) (point 140567 7 806));
T0 (S0 (point 346577 324 96) (point 140988 305 218) (point 140985 301 500) (point 140987 8 169) (point 140983 297 163) (point 140984 8 41)) (S0 (point 346578 320 110) (point 140981 305 145) (point 140979 301 427) (point 140980 7 1323) (point 140977 297 96) (point 140978 7 1195)) (S0 (point 346579 312 187) (point 140975 305 72) (point 140973 301 354) (point 140974 7 1129) (point 140971 297 29) (point 140972 7 1001)) (S0 (point 346580 307 259) (point 140969 304 400) (point 140966 301 281) (point 140967 7 935) (point 140964 296 987) (point 140965 7 807));
T0 (S0 (point 346112 324 97) (point 141374 305 219) (point 141372 301 501) (point 141373 8 170) (point 141370 297 164) (point 141371 8 42)) (S0 (point 346113 320 111) (point 141367 305 146) (point 141365 301 428) (point 141366 7 1324) (point 141363 297 97) (point 141364 7 1196)) (S0 (point 346114 312 188) (point 141361 305 73) (point 141359 301 355) (point 141360 7 1130) (point 141357 297 30) (point 141358 7 1002)) (S0 (point 346115 307 260) (point 141355 305 0) (point 141353 301 282) (point 141354 7 936) (point 141350 296 988) (point 141352 7 808));
T0 (S0 (point 345663 324 98) (point 141811 305 220) (point 141809 301 502) (point 141810 8 171) (point 141807 297 165) (point 141808 8 43)) (S0 (point 345665 320 112) (point 141805 305 147) (point 141802 301 429) (point 141803 7 1325) (point 141800 297 98) (point 141801 7 1197)) (S0 (point 345666 312 189) (point 141798 305 74) (point 141796 301 356) (point 141797 7 1131) (point 141793 297 31) (point 141795 7 1003)) (S0 (point 345667 307 261) (point 141791 305 1) (point 141789 301 283) (point 141790 7 937) (point 141787 296 989) (point 141788 7 809));
T0 (S0 (point 345216 324 99) (point 142248 305 221) (point 142245 301 503) (point 142246 8 172) (point 142243 297 166) (point 142244 8 44)) (S0 (point 345217 320 113) (point 142241 305 148) (point 142239 301 430) (point 142240 7 1326) (point 142236 297 99) (point 142238 7 1198)) (S0 (point 345218 312 190) (point 142234 305 75) (point 142232 301 357) (point 142233 7 1132) (point 142230 297 32) (point 142231 7 1004)) (S0 (point 345219 307 262) (point 142227 305 2) (point 142225 301 284) (point 142226 7 938) (point 142223 296 990) (point 142224 7 810));
T0 (S0 (point 344772 324 100) (point 142645 305 222) (point 142643 301 504) (point 142644 8 173) (point 142640 297 167) (point 142642 8 45)) (S0 (point 344773 320 114) (point 142638 305 149) (point 142636 301 431) (point 142637 7 1327) (point 142634 297 100) (point 142635 7 1199)) (S0 (point 344775 312 191) (point 142631 305 76) (point 142629 301 358) (point 142630 7 1133) (point 142627 297 33) (point 142628 7 1005)) (S0 (point 344776 307 263) (point 142625 305 3) (point 142623 301 285) (point 142624 7 939) (point 142620 296 991) (point 142621 7 811));
T0 (S0 (point 344364 324 101) (point 143032 305 223) (point 143030 301 505) (point 143031 8 174) (point 143028 297 168) (point 143029 8 46)) (S0 (point 344365 320 115) (point 143026 305 150) (point 143024 301 432) (point 143025 7 1328) (point 143022 297 101) (point 143023 7 1200)) (S0 (point 344367 312 192) (point 143020 305 77) (point 143018 301 359) (point 143019 7 1134) (point 143015 297 34) (point 143016 7 1006)) (S0 (point 344368 307 264) (point 143013 305 4) (point 143011 301 286) (point 143012 7 940) (point 143009 296 992) (point 143010 7 812));
T0 (S0 (point 343936 324 102) (point 143431 305 224) (point 143429 301 506) (point 143430 8 175) (point 143427 297 169) (point 143428 8 47)) (S0 (point 343937 320 116) (point 143425 305 151) (point 143423 301 433) (point 143424 7 1329) (point 143420 297 102) (point 143421 7 1201)) (S0 (point 343938 312 193) (point 143418 305 78) (point 143416 301 360) (point 143417 7 1135) (point 143414 297 35) (point 143415 7 1007)) (S0 (point 343939 307 265) (point 143412 305 5) (point 143410 301 287) (point 143411 7 941) (point 143408 296 993) (point 143409 7 813));
T0 (S0 (point 343529 324 103) (point 143815 305 225) (point 143813 301 507) (point 143814 8 176) (point 143810 297 170) (point 143811 8 48)) (S0 (point 343530 320 117) (point 143808 305 152) (point 143806 301 434) (point 143807 7 1330) (point 143804 297 103) (point 143805 7 1202)) (S0 (point 343531 312 194) (point 143800 305 79) (point 143798 301 361) (point 143799 7 1136) (point 143796 297 36) (point 143797 7 1008)) (S0 (point 343532 307 266) (point 143794 305 6) (point 143792 301 288) (point 143793 7 942) (point 143790 296 994) (point 143791 7 814));
T0 (S0 (point 343083 324 104) (point 144245 305 226) (point 144243 301 508) (point 144244 8 177) (point 144241 297 171) (point 144242 8 49)) (S0 (point 343084 320 118) (point 144238 305 153) (point 144236 301 435) (point 144237 7 1331) (point 144234 297 104) (point 144235 7 1203)) (S0 (point 343085 312 195) (point 144232 305 80) (point 144229 301 362) (point 144231 7 1137) (point 144227 297 37) (point 144228 7 1009)) (S0 (point 343087 307 267) (point 144225 305 7) (point 144223 301 289) (point 144224 7 943) (point 144221 296 995) (point 144222 7 815));
T0 (S0 (point 342655 324 105) (point 144682 305 227) (point 144680 301 509) (point 144681 8 178) (point 144678 297 172) (point 144679 8 50)) (S0 (point 342656 320 119) (point 144676 305 154) (point 144673 301 436) (point 144675 7 1332) (point 144671 297 105) (point 144672 7 1204)) (S0 (point 342657 312 196) (point 144669 305 81) (point 144667 301 363) (point 144668 7 1138) (point 144665 297 38) (point 144666 7 1010)) (S0 (point 342658 307 268) (point 144662 305 8) (point 144660 301 290) (point 144661 7 944) (point 144658 296 996) (point 144659 7 816));
T0 (S0 (point 342221 324 106) (point 145091 305 228) (point 145087 301 510) (point 145090 8 179) (point 145085 297 173) (point 145086 8 51)) (S0 (point 342222 320 120) (point 145083 305 155) (point 145081 301 437) (point 145082 7 1333) (point 145079 297 106) (point 145080 7 1205)) (S0 (point 342223 312 197) (point 145076 305 82) (point 145074 301 364) (point 145075 7 1139) (point 145072 297 39) (point 145073 7 1011)) (S0 (point 342224 307 269) (point 145070 305 9) (point 145067 301 291) (point 145068 7 945) (point 145065 296 997) (point 145066 7 817));
T0 (S0 (point 341768 324 107) (point 145477 305 229) (point 145475 301 511) (point 145476 8 180) (point 145473 297 174) (point 145474 8 52)) (S0 (point 341769 320 121) (point 145471 305 156) (point 145469 301 438) (point 145470 7 1334) (point 145467 297 107) (point 145468 7 1206)) (S0 (point 341771 312 198) (point 145465 305 83) (point 145462 301 365) (point 145463 7 1140) (point 145460 297 40) (point 145461 7 1012)) (S0 (point 341772 307 270) (point 145458 305 10) (point 145456 301 292) (point 145457 7 946) (point 145454 296 998) (point 145455 7 818));
T0 (S0 (point 341325 324 108) (point 145873 305 230) (point 145871 301 512) (point 145872 8 181) (point 145869 297 175) (point 145870 8 53)) (S0 (point 341327 320 122) (point 145867 305 157) (point 145865 301 439) (point 145866 7 1335) (point 145863 297 108) (point 145864 7 1207)) (S0 (point 341328 312 199) (point 145861 305 84) (point 145859 301 366) (point 145860 7 1141) (point 145857 297 41) (point 145858 7 1013)) (S0 (point 341329 307 271) (point 145855 305 11) (point 145853 301 293) (point 145854 7 947) (point 145851 296 999) (point 145852 7 819));
T0 (S0 (point 339753 324 109) (point 146262 305 231) (point 146260 301 513) (point 146261 8 182) (point 146258 297 176) (point 146259 8 54)) (S0 (point 339766 320 123) (point 146256 305 158) (point 146254 301 440) (point 146255 7 1336) (point 146252 297 109) (point 146253 7 1208)) (S0 (point 339778 312 200) (point 146250 305 85) (point 146248 301 367) (point 146249 7 1142) (point 146246 297 42) (point 146247 7 1014)) (S0 (point 339786 307 272) (point 146244 305 12) (point 146242 301 294) (point 146243 7 948) (point 146240 296 1000) (point 146241 7 820));
T0 (S0 (point 334614 324 110) (point 146682 305 232) (point 146680 301 514) (point 146681 8 183) (point 146677 297 177) (point 146679 8 55)) (S0 (point 334623 320 124) (point 146675 305 159) (point 146673 301 441) (point 146674 7 1337) (point 146671 297 110) (point 146672 7 1209)) (S0 (point 334636 312 201) (point 146668 305 86) (point 146666 301 368) (point 146667 7 1143) (point 146664 297 43) (point 146665 7 1015)) (S0 (point 334642 307 273) (point 146662 305 13) (point 146660 301 295) (point 146661 7 949) (point 146657 296 1001) (point 146658 7 821));
T0 (S0 (point 329913 324 111) (point 147118 305 233) (point 147116 301 515) (point 147117 8 184) (point 147114 297 178) (point 147115 8 56)) (S0 (point 329926 320 125) (point 147111 305 160) (point 147109 301 442) (point 147110 7 1338) (point 147107 297 111) (point 147108 7 1210)) (S0 (point 329939 312 202) (point 147105 305 87) (point 147103 301 369) (point 147104 7 1144) (point 147100 297 44) (point 147101 7 1016)) (S0 (point 329948 307 274) (point 147098 305 14) (point 147096 301 296) (point 147097 7 950) (point 147094 296 1002) (point 147095 7 822));
T0 (S0 (point 324307 324 112) (point 147528 305 234) (point 147526 301 516) (point 147527 8 185) (point 147524 297 179) (point 147525 8 57)) (S0 (point 324318 320 126) (point 147522 305 161) (point 147520 301 443) (point 147521 7 1339) (point 147518 297 112) (point 147519 7 1211)) (S0 (point 324329 312 203) (point 147516 305 88) (point 147514 301 370) (point 147515 7 1145) (point 147512 297 45) (point 147513 7 1017)) (S0 (point 324337 307 275) (point 147510 305 15) (point 147508 301 297) (point 147509 7 951) (point 147506 296 1003) (point 147507 7 823));
T0 (S0 (point 318722 324 113) (point 147922 305 235) (point 147920 301 517) (point 147921 8 186) (point 147918 297 180) (point 147919 8 58)) (S0 (point 318734 320 127) (point 147916 305 162) (point 147914 301 444) (point 147915 7 1340) (point 147912 297 113) (point 147913 7 1212)) (S0 (point 318747 312 204) (point 147910 305 89) (point 147908 301 371) (point 147909 7 1146) (point 147906 297 46) (point 147907 7 1018)) (S0 (point 318753 307 276) (point 147904 305 16) (point 147902 301 298) (point 147903 7 952) (point 147900 296 1004) (point 147901 7 824));
T0 (S0 (point 313054 324 114) (point 148320 305 236) (point 148318 301 518) (point 148319 8 187) (point 148316 297 181) (point 148317 8 59)) (S0 (point 313065 320 128) (point 148313 305 163) (point 148311 301 445) (point 148312 7 1341) (point 148309 297 114) (point 148310 7 1213)) (S0 (point 313076 312 205) (point 148307 305 90) (point 148304 301 372) (point 148306 7 1147) (point 148302 297 47) (point 148303 7 1019)) (S0 (point 313082 307 277) (point 148300 305 17) (point 148298 301 299) (point 148299 7 953) (point 148296 296 1005) (point 148297 7 825));
T0 (S0 (point 307372 324 115) (point 148713 305 237) (point 148711 301 519) (point 148712 8 188) (point 148709 297 182) (point 148710 8 60)) (S0 (point 307383 320 129) (point 148707 305 164) (point 148705 301 446) (point 148706 7 1342) (point 148703 297 115) (point 148704 7 1214)) (S0 (point 307394 312 206) (point 148701 305 91) (point 148699 301 373) (point 148700 7 1148) (point 148697 297 48) (point 148698 7 1020)) (S0 (point 307402 307 278) (point 148695 305 18) (point 148693 301 300) (point 148694 7 954) (point 148691 296 1006) (point 148692 7 826));
T0 (S0 (point 301928 324 116) (point 149117 305 238) (point 149114 301 520) (point 149116 8 189) (point 149112 297 183) (point 149113 8 61)) (S0 (point 301939 320 130) (point 149110 305 165) (point 149108 301 447) (point 149109 7 1343) (point 149106 297 116) (point 149107 7 1215)) (S0 (point 301950 312 207) (point 149103 305 92) (point 149101 301 374) (point 149102 7 1149) (point 149099 297 49) (point 149100 7 1021)) (S0 (point 301957 307 279) (point 149097 305 19) (point 149094 301 301) (point 149095 7 955) (point 149092 296 1007) (point 149093 7 827));
T0 (S0 (point 296523 324 117) (point 149553 305 239) (point 149551 301 521) (point 149552 8 190) (point 149549 297 184) (point 149550 8 62)) (S0 (point 296534 320 131) (point 149546 305 166) (point 149544 301 448) (point 149545 7 1344) (point 149542 297 117) (point 149543 7 1216)) (S0 (point 296546 312 208) (point 149540 305 93) (point 149537 301 375) (point 149538 7 1150) (point 149535 297 50) (point 149536 7 1022)) (S0 (point 296554 307 280) (point 149533 305 20) (point 149531 301 302) (point 149532 7 956) (point 149528 296 1008) (point 149530 7 828));
T0 (S0 (point 291198 324 118) (point 149981 305 240) (point 149979 301 522) (point 149980 8 191) (point 149977 297 185) (point 149978 8 63)) (S0 (point 291209 320 132) (point 149975 305 167) (point 149973 301 449) (point 149974 7 1345) (point 149971 297 118) (point 149972 7 1217)) (S0 (point 291220 312 209) (point 149969 305 94) (point 149967 301 376) (point 149968 7 1151) (point 149965 297 51) (point 149966 7 1023)) (S0 (point 291228 307 281) (point 149963 305 21) (point 149961 301 303) (point 149962 7 957) (point 149959 296 1009) (point 149960 7 829));
T0 (S0 (point 285739 324 119) (point 150373 305 241) (point 150371 301 523) (point 150372 8 192) (point 150369 297 186) (point 150370 8 64)) (S0 (point 285750 320 133) (point 150367 305 168) (point 150365 301 450) (point 150366 7 1346) (point 150363 297 119) (point 150364 7 1218)) (S0 (point 285761 312 210) (point 150361 305 95) (point 150359 301 377) (point 150360 7 1152) (point 150357 297 52) (point 150358 7 1024)) (S0 (point 285769 307 282) (point 150355 305 22) (point 150353 301 304) (point 150354 7 958) (point 150351 296 1010) (point 150352 7 830));
T0 (S0 (point 281085 324 120) (point 150762 305 242) (point 150760 301 524) (point 150761 8 193) (point 150758 297 187) (point 150759 8 65)) (S0 (point 281096 320 134) (point 150756 305 169) (point 150754 301 451) (point 150755 7 1347) (point 150752 297 120) (point 150753 7 1219)) (S0 (point 281107 312 211) (point 150749 305 96) (point 150747 301 378) (point 150748 7 1153) (point 150745 297 53) (point 150746 7 1025)) (S0 (point 281115 307 283) (point 150743 305 23) (point 150741 301 305) (point 150742 7 959) (point 150739 296 1011) (point 150740 7 831));
T0 (S0 (point 278307 324 121) (point 151163 305 243) (point 151161 301 525) (point 151162 8 194) (point 151159 297 188) (point 151160 8 66)) (S0 (point 278318 320 135) (point 151156 305 170) (point 151154 301 452) (point 151155 8 0) (point 151152 297 121) (point 151153 7 1220)) (S0 (point 278329 312 212) (point 151150 305 97) (point 151148 301 379) (point 151149 7 1154) (point 151146 297 54) (point 151147 7 1026)) (S0 (point 278336 308 0) (point 151144 305 24) (point 151142 301 306) (point 151143 7 960) (point 151140 296 1012) (point 151141 7 832));
T0 (S0 (point 272946 324 122) (point 151552 305 244) (point 151550 301 526) (point 151551 8 195) (point 151548 297 189) (point 151549 8 67)) (S0 (point 272957 320 136) (point 151546 305 171) (point 151544 301 453) (point 151545 8 1) (point 151541 297 122) (point 151542 7 1221)) (S0 (point 272968 312 213) (point 151539 305 98) (point 151537 301 380) (point 151538 7 1155) (point 151535 297 55) (point 151536 7 1027)) (S0 (point 272975 308 1) (point 151532 305 25) (point 151530 301 307) (point 151531 7 961) (point 151528 296 1013) (point 151529 7 833));
T0 (S0 (point 358795 324 123) (point 151987 305 245) (point 151985 301 527) (point 151986 8 196) (point 151982 297 190) (point 151983 8 68)) (S0 (point 358806 320 137) (point 151980 305 172) (point 151978 301 454) (point 151979 8 2) (point 151976 297 123) (point 151977 7 1222)) (S0 (point 358817 312 214) (point 151973 305 99) (point 151971 301 381) (point 151972 7 1156) (point 151969 297 56) (point 151970 7 1028)) (S0 (point 358825 308 2) (point 151967 305 26) (point 151964 301 308) (point 151966 7 962) (point 151962 296 1014) (point 151963 7 834));
T0 (S0 (point 354361 324 124) (point 152425 305 246) (point 152423 301 528) (point 152424 8 197) (point 152421 297 191) (point 152422 8 69)) (S0 (point 354377 320 138) (point 152418 305 173) (point 152416 301 455) (point 152417 8 3) (point 152414 297 124) (point 152415 7 1223)) (S0 (point 354389 312 215) (point 152412 305 100) (point 152409 301 382) (point 152411 7 1157) (point 152407 297 57) (point 152408 7 1029)) (S0 (point 354397 308 3) (point 152405 305 27) (point 152403 301 309) (point 152404 7 963) (point 152401 296 1015) (point 152402 7 835));
T0 (S0 (point 349950 324 125) (point 152828 305 247) (point 152826 301 529) (point 152827 8 198) (point 152824 297 192) (point 152825 8 70)) (S0 (point 349962 320 139) (point 152822 305 174) (point 152820 301 456) (point 152821 8 4) (point 152818 297 125) (point 152819 7 1224)) (S0 (point 349974 312 216) (point 152816 305 101) (point 152814 301 383) (point 152815 7 1158) (point 152812 297 58) (point 152813 7 1030)) (S0 (point 349980 308 4) (point 152810 305 28) (point 152808 301 310) (point 152809 7 964) (point 152806 296 1016) (point 152807 7 836));
T0 (S0 (point 345550 324 126) (point 153223 305 248) (point 153221 301 530) (point 153222 8 199) (point 153219 297 193) (point 153220 8 71)) (S0 (point 345551 320 140) (point 153217 305 175) (point 153215 301 457) (point 153216 8 5) (point 153213 297 126) (point 153214 7 1225)) (S0 (point 345558 312 217) (point 153211 305 102) (point 153209 301 384) (point 153210 7 1159) (point 153207 297 59) (point 153208 7 1031)) (S0 (point 345565 308 5) (point 153205 305 29) (point 153202 301 311) (point 153203 7 965) (point 153200 296 1017) (point 153201 7 837));
T0 (S0 (point 341187 324 127) (point 153617 305 249) (point 153615 301 531) (point 153616 8 200) (point 153613 297 194) (point 153614 8 72)) (S0 (point 341188 320 141) (point 153610 305 176) (point 153608 301 458) (point 153609 8 6) (point 153606 297 127) (point 153607 7 1226)) (S0 (point 341192 312 218) (point 153604 305 103) (point 153602 301 385) (point 153603 7 1160) (point 153600 297 60) (point 153601 7 1032)) (S0 (point 341195 308 6) (point 153598 305 30) (point 153596 301 312) (point 153597 7 966) (point 153592 296 1018) (point 153595 7 838));
T0 (S0 (point 289865 324 128) (point 154019 305 250) (point 154017 301 532) (point 154018 8 201) (point 154015 297 195) (point 154016 8 73)) (S0 (point 289966 320 142) (point 154013 305 177) (point 154010 301 459) (point 154011 8 7) (point 154008 297 128) (point 154009 7 1227)) (S0 (point 290067 312 219) (point 154006 305 104) (point 154004 301 386) (point 154005 7 1161) (point 154001 297 61) (point 154003 7 1033)) (S0 (point 290135 308 7) (point 153999 305 31) (point 153997 301 313) (point 153998 7 967) (point 153995 296 1019) (point 153996 7 839));
T0 (S0 (point 279317 324 129) (point 154424 305 251) (point 154421 301 533) (point 154422 8 202) (point 154419 297 196) (point 154420 8 74)) (S0 (point 280361 320 143) (point 154417 305 178) (point 154415 301 460) (point 154416 8 8) (point 154413 297 129) (point 154414 7 1228)) (S0 (point 280541 312 220) (point 154411 305 105) (point 154409 301 387) (point 154410 7 1162) (point 154407 297 62) (point 154408 7 1034)) (S0 (point 280615 308 8) (point 154404 305 32) (point 154402 301 314) (point 154403 7 968) (point 154400 296 1020) (point 154401 7 840));
T0 (S0 (point 334890 324 130) (point 154834 305 252) (point 154832 301 534) (point 154833 8 203) (point 154830 297 197) (point 154831 8 75)) (S0 (point 334892 320 144) (point 154828 305 179) (point 154826 301 461) (point 154827 8 9) (point 154824 297 130) (point 154825 7 1229)) (S0 (point 334893 312 221) (point 154822 305 106) (point 154820 301 388) (point 154821 7 1163) (point 154818 297 63) (point 154819 7 1035)) (S0 (point 334894 308 9) (point 154816 305 33) (point 154814 301 315) (point 154815 7 969) (point 154811 296 1021) (point 154812 7 841));
T0 (S0 (point 334432 324 131) (point 155245 305 253) (point 155243 301 535) (point 155244 8 204) (point 155241 297 198) (point 155242 8 76)) (S0 (point 334433 320 145) (point 155239 305 180) (point 155237 301 462) (point 155238 8 10) (point 155235 297 131) (point 155236 7 1230)) (S0 (point 334435 312 222) (point 155233 305 107) (point 155231 301 389) (point 155232 7 1164) (point 155229 297 64) (point 155230 7 1036)) (S0 (point 334436 308 10) (point 155227 305 34) (point 155225 301 316) (point 155226 7 970) (point 155223 296 1022) (point 155224 7 842))].
Definition route q := nth (Z.to_nat q) rows (hd (T0 (S0 (point 358791 324 68) (point 129635 305 190) (point 129633 301 472) (point 129634 8 141) (point 129631 297 135) (point 129632 8 13)) (S0 (point 358792 320 82) (point 129629 305 117) (point 129626 301 399) (point 129627 7 1295) (point 129624 297 68) (point 129625 7 1167)) (S0 (point 358793 312 159) (point 129622 305 44) (point 129620 301 326) (point 129621 7 1101) (point 129617 297 1) (point 129619 7 973)) (S0 (point 358794 307 231) (point 129615 304 372) (point 129613 301 253) (point 129614 7 907) (point 129611 296 959) (point 129612 7 779))) rows).

(* Each selected page is decoded at most once per certificate. Uncached
   pages retain the original lookup, so the table is exact everywhere. *)
Definition mask := List.repeat false 7 ++ [true] ++ [true] ++ List.repeat false 22 ++ [true] ++ List.repeat false 264 ++ [true] ++ [true] ++ List.repeat false 3 ++ [true] ++ List.repeat false 2 ++ [true] ++ [true] ++ List.repeat false 1 ++ [true] ++ [true] ++ List.repeat false 3 ++ [true] ++ List.repeat false 7 ++ [true] ++ List.repeat false 3 ++ [true] ++ List.repeat false 524 ++ [true].
Fixpoint memo (keys:list bool) (ps:list PrimString.string) :=
 match keys,ps with
 | b::ks,p::qs => (if b then Some (RV.decode p) else None)::memo ks qs
 | _,_ => []
 end.
Definition fetch xs ps p n :=
 match nth_error xs p with
 | Some (Some (Some es)) => nth_error es n
 | Some (Some None) => None
 | _ => row_at ps p n end.
Definition cache := fetch (memo mask cells) cells.
Lemma cache_ok m ps p n : fetch (memo m ps) ps p n = row_at ps p n.
Proof.
 unfold fetch. revert ps p. induction m as [|b m IH];intros [|x ps] [|p];cbn [nth_error memo];try reflexivity.
 - destruct b;[|reflexivity]. unfold row_at. cbn [nth_error]. now destruct (RV.decode x).
 - exact (IH ps p).
Qed.
Lemma cached p n : cache p n = row_at cells p n.
Proof. apply cache_ok. Qed.
Definition certified f t x l y :=
 member f (active l) 1 /\ member f (hit l) 1 /\
 route_eq f (eqtag l) 1 (VExprBinOp VBinEq (ref (rob x)) (ref (tag t))) /\
 route_eq f (eqepoch l) 1 (VExprBinOp VBinEq (ref (epoch_in x)) (ref (epoch t))) /\
 route_eq f (partial l) 1 (VExprBinOp VBinLAnd (ref (active l)) (ref (eqtag l))) /\
 route_eq f (hit l) 1 (VExprBinOp VBinLAnd (ref (partial l)) (ref (eqepoch l))) /\
 route_eq f (outp l) 65 (VExprCond (ref (hit l)) (expr (fields x)) y).
Definition bits4 u := join 4 2 (join 2 1 (ref (hit (s0 u))) (ref (hit (s1 u))))
  (join 2 1 (ref (hit (s2 u))) (ref (hit (s3 u)))).
Definition test f q :=
 let t := LdOwnerPins.route q in let u := route q in
 id (outp (s0 u)) = id (ag (ExLoadAgPins.route q)) /\
 route_eq f (accept (ExLoadAgPins.route q)) 1 (VExprUniOp VUniOr (bits4 u)) /\
 certified f t src0 (s0 u) (ref (outp (s1 u))) /\
 certified f t src1 (s1 u) (ref (outp (s2 u))) /\
 certified f t src2 (s2 u) (ref (outp (s3 u))) /\
 certified f t src3 (s3 u) (RV.lit 65 0).
Lemma transport f g q : (forall p n, f p n = g p n) -> test f q -> test g q.
Proof. intros E T. unfold test,certified,member,route_eq in T |- *. repeat rewrite E in T. exact T. Qed.
Definition stageb f t x l y :=
 widthb f (active l) 1 && widthb f (hit l) 1 &&
 routeb f (eqtag l) 1 (VExprBinOp VBinEq (ref (rob x)) (ref (tag t))) &&
 routeb f (eqepoch l) 1 (VExprBinOp VBinEq (ref (epoch_in x)) (ref (epoch t))) &&
 routeb f (partial l) 1 (VExprBinOp VBinLAnd (ref (active l)) (ref (eqtag l))) &&
 routeb f (hit l) 1 (VExprBinOp VBinLAnd (ref (partial l)) (ref (eqepoch l))) &&
 routeb f (outp l) 65 (VExprCond (ref (hit l)) (expr (fields x)) y).
Definition testb f q :=
 let t := LdOwnerPins.route q in let u := route q in
 (id (outp (s0 u)) =? id (ag (ExLoadAgPins.route q))) &&
 routeb f (accept (ExLoadAgPins.route q)) 1 (VExprUniOp VUniOr (bits4 u)) &&
 stageb f t src0 (s0 u) (ref (outp (s1 u))) &&
 stageb f t src1 (s1 u) (ref (outp (s2 u))) &&
 stageb f t src2 (s2 u) (ref (outp (s3 u))) &&
 stageb f t src3 (s3 u) (RV.lit 65 0).
Lemma test_ok f q : testb f q = true -> test f q.
Proof.
 unfold testb,test,stageb,certified.
 intros T. repeat match goal with K : _ && _ = true |- _ => apply andb_true_iff in K; destruct K end.
 repeat first [apply conj|apply member_ok;assumption|apply route_ok;assumption|
               apply line_ok;assumption|apply Z.eqb_eq;assumption].
Qed.
Lemma checked : forallb (fun n => testb cache (Z.of_nat n)) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified q : 0<=q<64 -> test (row_at cells) q.
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 exact (transport _ _ _ cached (test_ok _ _ T)).
Qed.
Definition good_src x :=
 valid (fields x) /\ width (fields x) = 65 /\
 member (row_at cells) (rob x) 7 /\ member (row_at cells) (epoch_in x) 1 /\
 field (fields x) 8 3 = Some (Some (Tap (id (fun_in x)) 3 None (pg (fun_in x)) (ix (fun_in x)))).

(* The four source buses are built only from complete register wires. *)
Fixpoint complete f t :=
 match t with
 | Wire n a => match offset a with
   | Some _ => false
   | None => (0 <? n) && (Bus.size a =? n) &&
      widthb f (Pin (Bus.key a) (Bus.page a) (Bus.index a)) (Bus.size a)
   end
 | Cat l r => complete f l && complete f r && (0 <? width l)
             && (0 <? width r) && (width r <? 2^32)
 | _ => false end.
Lemma complete_ok t : complete cache t = true -> valid t.
Proof.
 induction t as [n|n a|l IH r J];cbn [complete valid];try discriminate.
 - unfold proper. destruct (offset a);try discriminate.
   rewrite !andb_true_iff,Z.ltb_lt,Z.eqb_eq. intros [[L E] P].
   apply member_ok in P. unfold member in P. cbn [pg ix id] in P. rewrite cached in P.
   exact (conj L (conj P E)).
 - rewrite !andb_true_iff,!Z.ltb_lt. intros [[[[A B] C] D] E].
   exact (conj (IH A) (conj (J B) (conj C (conj D E)))).
Qed.
Definition wired f x := complete f (fields x) &&
 widthb f (rob x) 7 && widthb f (epoch_in x) 1.
Lemma wired_ok x : wired cache x = true ->
 width (fields x) = 65 ->
 field (fields x) 8 3 = Some (Some (Tap (id (fun_in x)) 3 None (pg (fun_in x)) (ix (fun_in x)))) ->
 good_src x.
Proof.
 unfold wired. rewrite !andb_true_iff. intros [[F R] E] W T.
 apply member_ok in R,E. unfold member in R,E. rewrite cached in R,E.
 exact (conj (complete_ok _ F) (conj W (conj R (conj E T)))).
Qed.
Lemma srcs : good_src src0 /\ good_src src1 /\ good_src src2 /\ good_src src3.
Proof.
 assert (S:wired cache src0 && wired cache src1 && wired cache src2 && wired cache src3 = true)
  by (vm_compute;reflexivity).
 apply andb_true_iff in S as [S D]. apply andb_true_iff in S as [S C]. apply andb_true_iff in S as [A B].
 exact (conj (wired_ok _ A eq_refl eq_refl) (conj (wired_ok _ B eq_refl eq_refl)
  (conj (wired_ok _ C eq_refl eq_refl) (wired_ok _ D eq_refl eq_refl)))).
Qed.
End ExLoadAgPath.
