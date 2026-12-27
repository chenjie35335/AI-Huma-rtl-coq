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
From Huma Require Import HumaDutGprIqLayout.
From Huma Require Import HumaDutGprIqCache.
Module GprIqRead.
Import GprIqMask GprIqLayout.
Definition chains:=[
 [
 Hop (L 16303 139 10) (L 16304 395 28);
 Hop (L 16301 139 9) (L 16302 392 14);
 Hop (L 16299 139 8) (L 16300 390 32);
 Hop (L 16297 139 7) (L 16298 387 493);
 Hop (L 16295 139 6) (L 16296 385 168);
 Hop (L 16293 139 5) (L 16294 383 1016);
 Hop (L 16291 139 4) (L 16292 382 239);
 Hop (L 16289 139 3) (L 16290 380 756);
 Hop (L 16286 139 2) (L 16287 379 140);
 Hop (L 16284 139 1) (L 16285 377 70);
 Hop (L 16282 139 0) (L 16283 365 88);
 Hop (L 16280 138 10) (L 16281 360 428);
 Hop (L 16278 138 9) (L 16279 360 59);
 Hop (L 16276 138 8) (L 16277 359 61);
 Hop (L 16274 138 7) (L 16275 358 37);
 Hop (L 16272 138 6) (L 16273 357 211);
 Hop (L 16270 138 5) (L 16271 356 59);
 Hop (L 16268 138 4) (L 16269 355 167);
 Hop (L 16265 138 3) (L 16266 352 24);
 Hop (L 16263 138 2) (L 16264 348 117);
 Hop (L 16261 138 1) (L 16262 345 177);
 Hop (L 16259 138 0) (L 16260 342 266);
 Hop (L 16257 137 10) (L 16258 338 136);
 Hop (L 16255 137 9) (L 16256 332 108);
 Hop (L 16253 137 8) (L 16254 327 163);
 Hop (L 16251 137 7) (L 16252 323 828);
 Hop (L 16249 137 6) (L 16250 320 4);
 Hop (L 16247 137 5) (L 16248 312 110);
 Hop (L 16244 137 4) (L 16245 307 180);
 Hop (L 16242 137 3) (L 16243 304 253);
 Hop (L 16240 137 2) (L 16241 301 36);
 Hop (L 16238 137 1) (L 16239 296 780);
 Hop (L 16236 137 0) (L 16237 296 42);
 Hop (L 16234 136 10) (L 16235 294 11);
 Hop (L 16232 136 9) (L 16233 287 373);
 Hop (L 16230 136 8) (L 16231 286 395);
 Hop (L 16228 136 7) (L 16229 285 87);
 Hop (L 16226 136 6) (L 16227 279 484);
 Hop (L 16223 136 5) (L 16224 278 614);
 Hop (L 16221 136 4) (L 16222 277 7);
 Hop (L 16219 136 3) (L 16220 270 327);
 Hop (L 16217 136 2) (L 16218 269 432);
 Hop (L 16215 136 1) (L 16216 268 370);
 Hop (L 16213 136 0) (L 16214 268 9);
 Hop (L 16211 135 10) (L 16212 267 576);
 Hop (L 16209 135 9) (L 16210 259 12);
 Hop (L 16207 135 8) (L 16208 250 1025);
 Hop (L 16205 135 7) (L 16206 250 74);
 Hop (L 16202 135 6) (L 16203 247 100);
 Hop (L 16200 135 5) (L 16201 222 210);
 Hop (L 16198 135 4) (L 16199 218 227);
 Hop (L 16196 135 3) (L 16197 204 7);
 Hop (L 16194 135 2) (L 16195 197 285);
 Hop (L 16192 135 1) (L 16193 196 389);
 Hop (L 16190 135 0) (L 16191 195 21);
 Hop (L 16188 134 257) (L 16189 193 25);
 Hop (L 16186 134 256) (L 16187 190 535);
 Hop (L 16184 134 255) (L 16185 173 11);
 Hop (L 16181 134 254) (L 16182 163 200);
 Hop (L 16179 134 253) (L 16180 162 72);
 Hop (L 16177 134 252) (L 16178 161 122);
 Hop (L 16175 134 251) (L 16176 160 75);
 Hop (L 16173 134 250) (L 16174 156 1002);
 Hop (L 16172 134 249) (L 16172 134 249)];
 [
 Hop (L 16462 173 10) (L 16463 418 14);
 Hop (L 16460 173 9) (L 16461 416 417);
 Hop (L 16458 173 8) (L 16459 415 17);
 Hop (L 16456 173 7) (L 16457 407 361);
 Hop (L 16454 173 6) (L 16455 405 23);
 Hop (L 16452 173 5) (L 16453 402 45);
 Hop (L 16450 173 4) (L 16451 395 27);
 Hop (L 16448 173 3) (L 16449 392 13);
 Hop (L 16446 173 2) (L 16447 390 31);
 Hop (L 16443 173 1) (L 16445 387 492);
 Hop (L 16441 173 0) (L 16442 385 167);
 Hop (L 16439 172 10) (L 16440 383 1015);
 Hop (L 16437 172 9) (L 16438 382 238);
 Hop (L 16435 172 8) (L 16436 380 755);
 Hop (L 16432 172 7) (L 16434 379 139);
 Hop (L 16430 172 6) (L 16431 377 69);
 Hop (L 16428 172 5) (L 16429 365 87);
 Hop (L 16426 172 4) (L 16427 360 427);
 Hop (L 16424 172 3) (L 16425 360 58);
 Hop (L 16421 172 2) (L 16423 359 60);
 Hop (L 16419 172 1) (L 16420 358 36);
 Hop (L 16417 172 0) (L 16418 357 210);
 Hop (L 16415 171 10) (L 16416 356 58);
 Hop (L 16413 171 9) (L 16414 355 166);
 Hop (L 16411 171 8) (L 16412 352 23);
 Hop (L 16409 171 7) (L 16410 348 116);
 Hop (L 16407 171 6) (L 16408 345 176);
 Hop (L 16405 171 5) (L 16406 342 265);
 Hop (L 16403 171 4) (L 16404 338 135);
 Hop (L 16400 171 3) (L 16402 332 107);
 Hop (L 16398 171 2) (L 16399 327 162);
 Hop (L 16396 171 1) (L 16397 323 827);
 Hop (L 16394 171 0) (L 16395 320 3);
 Hop (L 16392 170 10) (L 16393 312 109);
 Hop (L 16390 170 9) (L 16391 307 179);
 Hop (L 16388 170 8) (L 16389 304 252);
 Hop (L 16386 170 7) (L 16387 301 35);
 Hop (L 16384 170 6) (L 16385 296 779);
 Hop (L 16382 170 5) (L 16383 296 41);
 Hop (L 16379 170 4) (L 16381 294 10);
 Hop (L 16377 170 3) (L 16378 287 372);
 Hop (L 16375 170 2) (L 16376 286 394);
 Hop (L 16373 170 1) (L 16374 285 86);
 Hop (L 16371 170 0) (L 16372 279 483);
 Hop (L 16369 169 10) (L 16370 278 613);
 Hop (L 16367 169 9) (L 16368 277 6);
 Hop (L 16365 169 8) (L 16366 270 326);
 Hop (L 16363 169 7) (L 16364 269 431);
 Hop (L 16361 169 6) (L 16362 268 369);
 Hop (L 16358 169 5) (L 16360 268 8);
 Hop (L 16356 169 4) (L 16357 267 575);
 Hop (L 16354 169 3) (L 16355 259 11);
 Hop (L 16352 169 2) (L 16353 250 1024);
 Hop (L 16350 169 1) (L 16351 250 73);
 Hop (L 16348 169 0) (L 16349 247 99);
 Hop (L 16346 168 229) (L 16347 222 209);
 Hop (L 16344 168 228) (L 16345 218 226);
 Hop (L 16342 168 227) (L 16343 204 6);
 Hop (L 16340 168 226) (L 16341 197 284);
 Hop (L 16337 168 225) (L 16339 196 388);
 Hop (L 16335 168 224) (L 16336 195 20);
 Hop (L 16333 168 223) (L 16334 193 24);
 Hop (L 16331 168 222) (L 16332 190 534);
 Hop (L 16330 168 221) (L 16330 168 221)];
 [
 Hop (L 16622 204 5) (L 16623 439 474);
 Hop (L 16619 204 4) (L 16620 436 331);
 Hop (L 16617 204 3) (L 16618 433 10);
 Hop (L 16615 204 2) (L 16616 428 106);
 Hop (L 16613 204 1) (L 16614 425 123);
 Hop (L 16611 204 0) (L 16612 419 411);
 Hop (L 16609 203 10) (L 16610 418 13);
 Hop (L 16607 203 9) (L 16608 416 416);
 Hop (L 16605 203 8) (L 16606 415 16);
 Hop (L 16603 203 7) (L 16604 407 360);
 Hop (L 16601 203 6) (L 16602 405 22);
 Hop (L 16598 203 5) (L 16599 402 44);
 Hop (L 16596 203 4) (L 16597 395 26);
 Hop (L 16594 203 3) (L 16595 392 12);
 Hop (L 16592 203 2) (L 16593 390 30);
 Hop (L 16590 203 1) (L 16591 387 491);
 Hop (L 16588 203 0) (L 16589 385 166);
 Hop (L 16586 202 10) (L 16587 383 1014);
 Hop (L 16584 202 9) (L 16585 382 237);
 Hop (L 16582 202 8) (L 16583 380 754);
 Hop (L 16580 202 7) (L 16581 379 138);
 Hop (L 16577 202 6) (L 16578 377 68);
 Hop (L 16575 202 5) (L 16576 365 86);
 Hop (L 16573 202 4) (L 16574 360 426);
 Hop (L 16571 202 3) (L 16572 360 57);
 Hop (L 16569 202 2) (L 16570 359 59);
 Hop (L 16567 202 1) (L 16568 358 35);
 Hop (L 16565 202 0) (L 16566 357 209);
 Hop (L 16563 201 10) (L 16564 356 57);
 Hop (L 16561 201 9) (L 16562 355 165);
 Hop (L 16559 201 8) (L 16560 352 22);
 Hop (L 16556 201 7) (L 16557 348 115);
 Hop (L 16554 201 6) (L 16555 345 175);
 Hop (L 16552 201 5) (L 16553 342 264);
 Hop (L 16550 201 4) (L 16551 338 134);
 Hop (L 16548 201 3) (L 16549 332 106);
 Hop (L 16546 201 2) (L 16547 327 161);
 Hop (L 16544 201 1) (L 16545 323 826);
 Hop (L 16542 201 0) (L 16543 320 2);
 Hop (L 16540 200 10) (L 16541 312 108);
 Hop (L 16538 200 9) (L 16539 307 178);
 Hop (L 16535 200 8) (L 16536 304 251);
 Hop (L 16533 200 7) (L 16534 301 34);
 Hop (L 16531 200 6) (L 16532 296 778);
 Hop (L 16529 200 5) (L 16530 296 40);
 Hop (L 16527 200 4) (L 16528 294 9);
 Hop (L 16524 200 3) (L 16525 287 371);
 Hop (L 16522 200 2) (L 16523 286 393);
 Hop (L 16520 200 1) (L 16521 285 85);
 Hop (L 16518 200 0) (L 16519 279 482);
 Hop (L 16516 199 10) (L 16517 278 612);
 Hop (L 16513 199 9) (L 16514 277 5);
 Hop (L 16511 199 8) (L 16512 270 325);
 Hop (L 16509 199 7) (L 16510 269 430);
 Hop (L 16507 199 6) (L 16508 268 368);
 Hop (L 16505 199 5) (L 16506 268 7);
 Hop (L 16503 199 4) (L 16504 267 574);
 Hop (L 16501 199 3) (L 16502 259 10);
 Hop (L 16499 199 2) (L 16500 250 1023);
 Hop (L 16497 199 1) (L 16498 250 72);
 Hop (L 16495 199 0) (L 16496 247 98);
 Hop (L 16492 198 360) (L 16493 222 208);
 Hop (L 16490 198 359) (L 16491 218 225);
 Hop (L 16489 198 358) (L 16489 198 358)];
 [
 Hop (L 16779 259 9) (L 16780 454 354);
 Hop (L 16777 259 8) (L 16778 452 636);
 Hop (L 16775 259 7) (L 16776 451 590);
 Hop (L 16773 259 6) (L 16774 448 220);
 Hop (L 16771 259 5) (L 16772 445 903);
 Hop (L 16769 259 4) (L 16770 441 1074);
 Hop (L 16767 259 3) (L 16768 439 473);
 Hop (L 16765 259 2) (L 16766 436 330);
 Hop (L 16763 259 1) (L 16764 433 9);
 Hop (L 16761 259 0) (L 16762 428 105);
 Hop (L 16759 258 10) (L 16760 425 122);
 Hop (L 16757 258 9) (L 16758 419 410);
 Hop (L 16754 258 8) (L 16756 418 12);
 Hop (L 16752 258 7) (L 16753 416 415);
 Hop (L 16750 258 6) (L 16751 415 15);
 Hop (L 16748 258 5) (L 16749 407 359);
 Hop (L 16746 258 4) (L 16747 405 21);
 Hop (L 16744 258 3) (L 16745 402 43);
 Hop (L 16742 258 2) (L 16743 395 25);
 Hop (L 16740 258 1) (L 16741 392 11);
 Hop (L 16738 258 0) (L 16739 390 29);
 Hop (L 16736 257 10) (L 16737 387 490);
 Hop (L 16733 257 9) (L 16735 385 165);
 Hop (L 16731 257 8) (L 16732 383 1013);
 Hop (L 16729 257 7) (L 16730 382 236);
 Hop (L 16727 257 6) (L 16728 380 753);
 Hop (L 16725 257 5) (L 16726 379 137);
 Hop (L 16723 257 4) (L 16724 377 67);
 Hop (L 16721 257 3) (L 16722 365 85);
 Hop (L 16719 257 2) (L 16720 360 425);
 Hop (L 16717 257 1) (L 16718 360 56);
 Hop (L 16715 257 0) (L 16716 359 58);
 Hop (L 16712 256 10) (L 16714 358 34);
 Hop (L 16710 256 9) (L 16711 357 208);
 Hop (L 16708 256 8) (L 16709 356 56);
 Hop (L 16706 256 7) (L 16707 355 164);
 Hop (L 16704 256 6) (L 16705 352 21);
 Hop (L 16702 256 5) (L 16703 348 114);
 Hop (L 16700 256 4) (L 16701 345 174);
 Hop (L 16698 256 3) (L 16699 342 263);
 Hop (L 16696 256 2) (L 16697 338 133);
 Hop (L 16694 256 1) (L 16695 332 105);
 Hop (L 16691 256 0) (L 16693 327 160);
 Hop (L 16689 255 10) (L 16690 323 825);
 Hop (L 16687 255 9) (L 16688 320 1);
 Hop (L 16685 255 8) (L 16686 312 107);
 Hop (L 16683 255 7) (L 16684 307 177);
 Hop (L 16681 255 6) (L 16682 304 250);
 Hop (L 16679 255 5) (L 16680 301 33);
 Hop (L 16677 255 4) (L 16678 296 777);
 Hop (L 16675 255 3) (L 16676 296 39);
 Hop (L 16673 255 2) (L 16674 294 8);
 Hop (L 16670 255 1) (L 16672 287 370);
 Hop (L 16668 255 0) (L 16669 286 392);
 Hop (L 16666 254 120) (L 16667 285 84);
 Hop (L 16664 254 119) (L 16665 279 481);
 Hop (L 16662 254 118) (L 16663 278 611);
 Hop (L 16660 254 117) (L 16661 277 4);
 Hop (L 16658 254 116) (L 16659 270 324);
 Hop (L 16656 254 115) (L 16657 269 429);
 Hop (L 16654 254 114) (L 16655 268 367);
 Hop (L 16652 254 113) (L 16653 268 6);
 Hop (L 16649 254 112) (L 16651 267 573);
 Hop (L 16648 254 111) (L 16648 254 111)];
 [
 Hop (L 16936 277 3) (L 16937 470 689);
 Hop (L 16934 277 2) (L 16935 466 675);
 Hop (L 16932 277 1) (L 16933 465 20);
 Hop (L 16930 277 0) (L 16931 461 201);
 Hop (L 16928 276 10) (L 16929 457 953);
 Hop (L 16926 276 9) (L 16927 456 49);
 Hop (L 16924 276 8) (L 16925 454 353);
 Hop (L 16922 276 7) (L 16923 452 635);
 Hop (L 16920 276 6) (L 16921 451 589);
 Hop (L 16917 276 5) (L 16918 448 219);
 Hop (L 16915 276 4) (L 16916 445 902);
 Hop (L 16913 276 3) (L 16914 441 1073);
 Hop (L 16911 276 2) (L 16912 439 472);
 Hop (L 16909 276 1) (L 16910 436 329);
 Hop (L 16906 276 0) (L 16907 433 8);
 Hop (L 16904 275 10) (L 16905 428 104);
 Hop (L 16902 275 9) (L 16903 425 121);
 Hop (L 16900 275 8) (L 16901 419 409);
 Hop (L 16898 275 7) (L 16899 418 11);
 Hop (L 16896 275 6) (L 16897 416 414);
 Hop (L 16894 275 5) (L 16895 415 14);
 Hop (L 16892 275 4) (L 16893 407 358);
 Hop (L 16890 275 3) (L 16891 405 20);
 Hop (L 16888 275 2) (L 16889 402 42);
 Hop (L 16886 275 1) (L 16887 395 24);
 Hop (L 16884 275 0) (L 16885 392 10);
 Hop (L 16882 274 10) (L 16883 390 28);
 Hop (L 16880 274 9) (L 16881 387 489);
 Hop (L 16878 274 8) (L 16879 385 164);
 Hop (L 16875 274 7) (L 16876 383 1012);
 Hop (L 16873 274 6) (L 16874 382 235);
 Hop (L 16871 274 5) (L 16872 380 752);
 Hop (L 16869 274 4) (L 16870 379 136);
 Hop (L 16867 274 3) (L 16868 377 66);
 Hop (L 16865 274 2) (L 16866 365 84);
 Hop (L 16863 274 1) (L 16864 360 424);
 Hop (L 16861 274 0) (L 16862 360 55);
 Hop (L 16859 273 10) (L 16860 359 57);
 Hop (L 16857 273 9) (L 16858 358 33);
 Hop (L 16855 273 8) (L 16856 357 207);
 Hop (L 16853 273 7) (L 16854 356 55);
 Hop (L 16851 273 6) (L 16852 355 163);
 Hop (L 16849 273 5) (L 16850 352 20);
 Hop (L 16847 273 4) (L 16848 348 113);
 Hop (L 16844 273 3) (L 16845 345 173);
 Hop (L 16842 273 2) (L 16843 342 262);
 Hop (L 16840 273 1) (L 16841 338 132);
 Hop (L 16838 273 0) (L 16839 332 104);
 Hop (L 16836 272 10) (L 16837 327 159);
 Hop (L 16834 272 9) (L 16835 323 824);
 Hop (L 16832 272 8) (L 16833 320 0);
 Hop (L 16830 272 7) (L 16831 312 106);
 Hop (L 16828 272 6) (L 16829 307 176);
 Hop (L 16826 272 5) (L 16827 304 249);
 Hop (L 16824 272 4) (L 16825 301 32);
 Hop (L 16822 272 3) (L 16823 296 776);
 Hop (L 16820 272 2) (L 16821 296 38);
 Hop (L 16818 272 1) (L 16819 294 7);
 Hop (L 16816 272 0) (L 16817 287 369);
 Hop (L 16812 271 95) (L 16813 286 391);
 Hop (L 16810 271 94) (L 16811 285 83);
 Hop (L 16808 271 93) (L 16809 279 480);
 Hop (L 16806 271 92) (L 16807 278 610);
 Hop (L 16805 271 91) (L 16805 271 91)];
 [
 Hop (L 17092 294 6) (L 17093 483 890);
 Hop (L 17090 294 5) (L 17091 482 596);
 Hop (L 17088 294 4) (L 17089 481 709);
 Hop (L 17086 294 3) (L 17087 477 118);
 Hop (L 17084 294 2) (L 17085 474 879);
 Hop (L 17081 294 1) (L 17083 472 880);
 Hop (L 17079 294 0) (L 17080 470 688);
 Hop (L 17077 293 10) (L 17078 466 674);
 Hop (L 17075 293 9) (L 17076 465 19);
 Hop (L 17073 293 8) (L 17074 461 200);
 Hop (L 17071 293 7) (L 17072 457 952);
 Hop (L 17069 293 6) (L 17070 456 48);
 Hop (L 17067 293 5) (L 17068 454 352);
 Hop (L 17065 293 4) (L 17066 452 634);
 Hop (L 17063 293 3) (L 17064 451 588);
 Hop (L 17061 293 2) (L 17062 448 218);
 Hop (L 17059 293 1) (L 17060 445 901);
 Hop (L 17057 293 0) (L 17058 441 1072);
 Hop (L 17055 292 10) (L 17056 439 471);
 Hop (L 17053 292 9) (L 17054 436 328);
 Hop (L 17050 292 8) (L 17052 433 7);
 Hop (L 17048 292 7) (L 17049 428 103);
 Hop (L 17046 292 6) (L 17047 425 120);
 Hop (L 17044 292 5) (L 17045 419 408);
 Hop (L 17042 292 4) (L 17043 418 10);
 Hop (L 17040 292 3) (L 17041 416 413);
 Hop (L 17038 292 2) (L 17039 415 13);
 Hop (L 17036 292 1) (L 17037 407 357);
 Hop (L 17034 292 0) (L 17035 405 19);
 Hop (L 17032 291 10) (L 17033 402 41);
 Hop (L 17030 291 9) (L 17031 395 23);
 Hop (L 17028 291 8) (L 17029 392 9);
 Hop (L 17026 291 7) (L 17027 390 27);
 Hop (L 17024 291 6) (L 17025 387 488);
 Hop (L 17022 291 5) (L 17023 385 163);
 Hop (L 17019 291 4) (L 17021 383 1011);
 Hop (L 17017 291 3) (L 17018 382 234);
 Hop (L 17015 291 2) (L 17016 380 751);
 Hop (L 17013 291 1) (L 17014 379 135);
 Hop (L 17011 291 0) (L 17012 377 65);
 Hop (L 17009 290 10) (L 17010 365 83);
 Hop (L 17007 290 9) (L 17008 360 423);
 Hop (L 17005 290 8) (L 17006 360 54);
 Hop (L 17003 290 7) (L 17004 359 56);
 Hop (L 17001 290 6) (L 17002 358 32);
 Hop (L 16999 290 5) (L 17000 357 206);
 Hop (L 16997 290 4) (L 16998 356 54);
 Hop (L 16995 290 3) (L 16996 355 162);
 Hop (L 16993 290 2) (L 16994 352 19);
 Hop (L 16991 290 1) (L 16992 348 112);
 Hop (L 16988 290 0) (L 16990 345 172);
 Hop (L 16986 289 10) (L 16987 342 261);
 Hop (L 16984 289 9) (L 16985 338 131);
 Hop (L 16982 289 8) (L 16983 332 103);
 Hop (L 16980 289 7) (L 16981 327 158);
 Hop (L 16978 289 6) (L 16979 323 823);
 Hop (L 16976 289 5) (L 16977 319 116);
 Hop (L 16974 289 4) (L 16975 312 105);
 Hop (L 16972 289 3) (L 16973 307 175);
 Hop (L 16970 289 2) (L 16971 304 248);
 Hop (L 16968 289 1) (L 16969 301 31);
 Hop (L 16966 289 0) (L 16967 296 775);
 Hop (L 16964 288 500) (L 16965 296 37);
 Hop (L 16963 288 499) (L 16963 288 499)]].
Definition route i:=nth i chains [].
Definition cache_pages:list nat:=[132;134;135;136;137;138;139;156;160;161;162;163;168;169;170;171;172;173;190;193;195;196;197;198;199;200;201;202;203;204;218;222;247;250;254;255;256;257;258;259;267;268;269;270;271;272;273;274;275;276;277;278;279;285;286;287;288;289;290;291;292;293;294;296;301;304;307;312;319;320;323;327;332;338;342;345;348;352;355;356;357;358;359;360;365;377;379;380;382;383;385;387;390;392;395;402;405;407;415;416;418;419;425;428;433;436;439;441;445;448;451;452;454;456;457;461;465;466;470;472;474;477;481;482;483]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f stored (take i) (route i)) (seq 0 6)=true.
Proof. apply (GprIqCache.sound [
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;true;false;true;true;true;true;true;true;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;
    true;true;true;true;false;false;false;false;true;true;true;true;true;true;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;
    false;true;false;true;true;true;true;true;true;true;true;true;true;false;false;false;
    false;false;false;false;false;false;false;false;false;false;true;false;false;false;true;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;false;false;true;false;false;false;true;true;
    true;true;true;true;false;false;false;false;false;false;false;true;true;true;true;true;
    true;true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;
    true;true;true;true;true;true;true;false;true;false;false;false;false;true;false;false;
    true;false;false;true;false;false;false;false;true;false;false;false;false;false;false;true;
    true;false;false;true;false;false;false;true;false;false;false;false;true;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;false;true;false;false;false;
    true;false;false;true;true;true;true;true;true;false;false;false;false;true;false;false;
    false;false;false;false;false;false;false;false;false;true;false;true;true;false;true;true;
    false;true;false;true;false;false;true;false;true;false;false;true;false;false;false;false;
    false;false;true;false;false;true;false;true;false;false;false;false;false;false;false;true;
    true;false;true;true;false;false;false;false;false;true;false;false;true;false;false;false;
    false;true;false;false;true;false;false;true;false;true;false;false;false;true;false;false;
    true;false;false;true;true;false;true;false;true;true;false;false;false;true;false;false;
    false;true;true;false;false;false;true;false;true;false;true;false;false;true;false;false;
    false;true;true;true] cache_pages stored take route (seq 0 6)).
  vm_compute. reflexivity. Qed.
Lemma count i : (i<6)%nat -> List.length (route i)=64%nat.
Proof. intro I. do 6 (destruct i;[reflexivity|]);lia. Qed.
Lemma address i : (i<6)%nat -> arg i=id (top (route i)).
Proof. intro I. do 6 (destruct i;[reflexivity|]);lia. Qed.
Lemma read d st l i :
 observed d st -> (l<6)%nat -> owner st (take l) 64 i ->
 word st (arg l)=held st i.
Proof.
 intros H L V. rewrite (address _ L).
 pose proof (proj1 (forallb_forall _ _) cert l (proj2 (in_seq 6 0 l) ltac:(lia))) as C.
 exact (selected d st H _ _ _ i _ 64 C (count _ L) fields V).
Qed.
End GprIqRead.
