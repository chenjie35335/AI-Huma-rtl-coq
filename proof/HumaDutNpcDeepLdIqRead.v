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
From Huma Require Import HumaDutNpcDeepLdIqLayout.
From Huma Require Import HumaDutGprIqCache.
Module NpcDeepLdIqRead.
Import GprIqMask NpcDeepLdIqLayout.
Definition chains:=[
[
 Hop (L 22773 265 7) (L 22774 454 401);
 Hop (L 22770 265 6) (L 22771 452 653);
 Hop (L 22768 265 5) (L 22769 451 612);
 Hop (L 22766 265 4) (L 22767 449 28);
 Hop (L 22764 265 3) (L 22765 446 102);
 Hop (L 22762 265 2) (L 22763 442 389);
 Hop (L 22759 265 1) (L 22760 439 517);
 Hop (L 22757 265 0) (L 22758 436 344);
 Hop (L 22755 264 10) (L 22756 433 28);
 Hop (L 22753 264 9) (L 22754 428 205);
 Hop (L 22751 264 8) (L 22752 426 9);
 Hop (L 22748 264 7) (L 22749 419 812);
 Hop (L 22746 264 6) (L 22747 418 53);
 Hop (L 22744 264 5) (L 22745 416 426);
 Hop (L 22742 264 4) (L 22743 415 31);
 Hop (L 22740 264 3) (L 22741 408 70);
 Hop (L 22738 264 2) (L 22739 405 122);
 Hop (L 22736 264 1) (L 22737 402 441);
 Hop (L 22734 264 0) (L 22735 395 29);
 Hop (L 22732 263 10) (L 22733 392 15);
 Hop (L 22730 263 9) (L 22731 390 33);
 Hop (L 22727 263 8) (L 22728 387 494);
 Hop (L 22725 263 7) (L 22726 385 169);
 Hop (L 22723 263 6) (L 22724 383 1017);
 Hop (L 22721 263 5) (L 22722 382 240);
 Hop (L 22719 263 4) (L 22720 380 757);
 Hop (L 22717 263 3) (L 22718 379 149);
 Hop (L 22715 263 2) (L 22716 377 72);
 Hop (L 22713 263 1) (L 22714 365 90);
 Hop (L 22711 263 0) (L 22712 360 430);
 Hop (L 22709 262 10) (L 22710 360 61);
 Hop (L 22706 262 9) (L 22707 359 63);
 Hop (L 22704 262 8) (L 22705 358 39);
 Hop (L 22702 262 7) (L 22703 357 213);
 Hop (L 22700 262 6) (L 22701 356 61);
 Hop (L 22698 262 5) (L 22699 355 169);
 Hop (L 22696 262 4) (L 22697 352 26);
 Hop (L 22694 262 3) (L 22695 348 119);
 Hop (L 22692 262 2) (L 22693 345 179);
 Hop (L 22690 262 1) (L 22691 342 268);
 Hop (L 22688 262 0) (L 22689 338 138);
 Hop (L 22685 261 10) (L 22686 332 110);
 Hop (L 22683 261 9) (L 22684 327 165);
 Hop (L 22681 261 8) (L 22682 323 830);
 Hop (L 22679 261 7) (L 22680 320 6);
 Hop (L 22677 261 6) (L 22678 312 112);
 Hop (L 22675 261 5) (L 22676 307 182);
 Hop (L 22673 261 4) (L 22674 304 255);
 Hop (L 22671 261 3) (L 22672 301 38);
 Hop (L 22669 261 2) (L 22670 296 782);
 Hop (L 22667 261 1) (L 22668 296 44);
 Hop (L 22664 261 0) (L 22665 294 13);
 Hop (L 22662 260 10) (L 22663 287 375);
 Hop (L 22660 260 9) (L 22661 286 397);
 Hop (L 22658 260 8) (L 22659 285 89);
 Hop (L 22656 260 7) (L 22657 279 486);
 Hop (L 22653 260 6) (L 22654 278 616);
 Hop (L 22651 260 5) (L 22652 277 9);
 Hop (L 22649 260 4) (L 22650 270 329);
 Hop (L 22647 260 3) (L 22648 269 434);
 Hop (L 22645 260 2) (L 22646 268 372);
 Hop (L 22642 260 1) (L 22643 268 11);
 Hop (L 22640 260 0) (L 22641 267 578);
 Hop (L 22639 259 14) (L 22639 259 14)];
[
 Hop (L 22612 210 3) (L 22613 439 518);
 Hop (L 22610 210 2) (L 22611 436 345);
 Hop (L 22608 210 1) (L 22609 433 29);
 Hop (L 22606 210 0) (L 22607 428 206);
 Hop (L 22604 209 10) (L 22605 426 10);
 Hop (L 22602 209 9) (L 22603 419 813);
 Hop (L 22600 209 8) (L 22601 418 54);
 Hop (L 22598 209 7) (L 22599 416 427);
 Hop (L 22596 209 6) (L 22597 415 32);
 Hop (L 22593 209 5) (L 22595 408 71);
 Hop (L 22591 209 4) (L 22592 405 123);
 Hop (L 22589 209 3) (L 22590 402 442);
 Hop (L 22587 209 2) (L 22588 395 30);
 Hop (L 22585 209 1) (L 22586 392 16);
 Hop (L 22583 209 0) (L 22584 390 34);
 Hop (L 22581 208 10) (L 22582 387 495);
 Hop (L 22579 208 9) (L 22580 385 170);
 Hop (L 22577 208 8) (L 22578 383 1018);
 Hop (L 22575 208 7) (L 22576 382 241);
 Hop (L 22572 208 6) (L 22574 380 758);
 Hop (L 22570 208 5) (L 22571 379 150);
 Hop (L 22568 208 4) (L 22569 377 73);
 Hop (L 22566 208 3) (L 22567 365 91);
 Hop (L 22564 208 2) (L 22565 360 431);
 Hop (L 22561 208 1) (L 22563 360 62);
 Hop (L 22559 208 0) (L 22560 359 64);
 Hop (L 22557 207 10) (L 22558 358 40);
 Hop (L 22555 207 9) (L 22556 357 214);
 Hop (L 22553 207 8) (L 22554 356 62);
 Hop (L 22550 207 7) (L 22552 355 170);
 Hop (L 22548 207 6) (L 22549 352 27);
 Hop (L 22546 207 5) (L 22547 348 120);
 Hop (L 22544 207 4) (L 22545 345 180);
 Hop (L 22542 207 3) (L 22543 342 269);
 Hop (L 22540 207 2) (L 22541 338 139);
 Hop (L 22538 207 1) (L 22539 332 111);
 Hop (L 22536 207 0) (L 22537 327 166);
 Hop (L 22534 206 10) (L 22535 323 831);
 Hop (L 22532 206 9) (L 22533 320 7);
 Hop (L 22529 206 8) (L 22531 312 113);
 Hop (L 22527 206 7) (L 22528 307 183);
 Hop (L 22525 206 6) (L 22526 304 256);
 Hop (L 22523 206 5) (L 22524 301 39);
 Hop (L 22521 206 4) (L 22522 296 783);
 Hop (L 22519 206 3) (L 22520 296 45);
 Hop (L 22517 206 2) (L 22518 294 14);
 Hop (L 22515 206 1) (L 22516 287 376);
 Hop (L 22513 206 0) (L 22514 286 398);
 Hop (L 22511 205 10) (L 22512 285 90);
 Hop (L 22508 205 9) (L 22510 279 487);
 Hop (L 22506 205 8) (L 22507 278 617);
 Hop (L 22504 205 7) (L 22505 277 10);
 Hop (L 22502 205 6) (L 22503 270 330);
 Hop (L 22500 205 5) (L 22501 269 435);
 Hop (L 22498 205 4) (L 22499 268 373);
 Hop (L 22496 205 3) (L 22497 268 12);
 Hop (L 22494 205 2) (L 22495 267 579);
 Hop (L 22492 205 1) (L 22493 265 8);
 Hop (L 22490 205 0) (L 22491 250 1028);
 Hop (L 22487 204 14) (L 22489 250 77);
 Hop (L 22485 204 13) (L 22486 247 104);
 Hop (L 22483 204 12) (L 22484 222 213);
 Hop (L 22481 204 11) (L 22482 218 230);
 Hop (L 22480 204 10) (L 22480 204 10)];
[
 Hop (L 22453 179 7) (L 22454 418 55);
 Hop (L 22451 179 6) (L 22452 416 428);
 Hop (L 22449 179 5) (L 22450 415 33);
 Hop (L 22447 179 4) (L 22448 408 72);
 Hop (L 22445 179 3) (L 22446 405 124);
 Hop (L 22443 179 2) (L 22444 402 443);
 Hop (L 22441 179 1) (L 22442 395 31);
 Hop (L 22439 179 0) (L 22440 392 17);
 Hop (L 22436 178 10) (L 22437 390 35);
 Hop (L 22434 178 9) (L 22435 387 496);
 Hop (L 22432 178 8) (L 22433 385 171);
 Hop (L 22430 178 7) (L 22431 383 1019);
 Hop (L 22428 178 6) (L 22429 382 242);
 Hop (L 22426 178 5) (L 22427 380 759);
 Hop (L 22424 178 4) (L 22425 379 151);
 Hop (L 22422 178 3) (L 22423 377 74);
 Hop (L 22420 178 2) (L 22421 365 92);
 Hop (L 22418 178 1) (L 22419 360 432);
 Hop (L 22415 178 0) (L 22416 360 63);
 Hop (L 22413 177 10) (L 22414 359 65);
 Hop (L 22411 177 9) (L 22412 358 41);
 Hop (L 22409 177 8) (L 22410 357 215);
 Hop (L 22407 177 7) (L 22408 356 63);
 Hop (L 22405 177 6) (L 22406 355 171);
 Hop (L 22403 177 5) (L 22404 352 28);
 Hop (L 22401 177 4) (L 22402 348 121);
 Hop (L 22399 177 3) (L 22400 345 181);
 Hop (L 22397 177 2) (L 22398 342 270);
 Hop (L 22394 177 1) (L 22395 338 140);
 Hop (L 22392 177 0) (L 22393 332 112);
 Hop (L 22390 176 10) (L 22391 327 167);
 Hop (L 22388 176 9) (L 22389 323 832);
 Hop (L 22386 176 8) (L 22387 320 8);
 Hop (L 22384 176 7) (L 22385 312 114);
 Hop (L 22382 176 6) (L 22383 307 184);
 Hop (L 22380 176 5) (L 22381 304 257);
 Hop (L 22378 176 4) (L 22379 301 40);
 Hop (L 22376 176 3) (L 22377 296 784);
 Hop (L 22373 176 2) (L 22374 296 46);
 Hop (L 22371 176 1) (L 22372 294 15);
 Hop (L 22369 176 0) (L 22370 287 377);
 Hop (L 22367 175 10) (L 22368 286 399);
 Hop (L 22365 175 9) (L 22366 285 91);
 Hop (L 22363 175 8) (L 22364 279 488);
 Hop (L 22361 175 7) (L 22362 278 618);
 Hop (L 22359 175 6) (L 22360 277 11);
 Hop (L 22357 175 5) (L 22358 270 331);
 Hop (L 22355 175 4) (L 22356 269 436);
 Hop (L 22352 175 3) (L 22353 268 374);
 Hop (L 22350 175 2) (L 22351 268 13);
 Hop (L 22348 175 1) (L 22349 267 580);
 Hop (L 22346 175 0) (L 22347 265 9);
 Hop (L 22344 174 11) (L 22345 250 1029);
 Hop (L 22342 174 10) (L 22343 250 78);
 Hop (L 22340 174 9) (L 22341 247 105);
 Hop (L 22338 174 8) (L 22339 222 214);
 Hop (L 22336 174 7) (L 22337 218 231);
 Hop (L 22334 174 6) (L 22335 210 4);
 Hop (L 22331 174 5) (L 22332 197 288);
 Hop (L 22329 174 4) (L 22330 196 392);
 Hop (L 22327 174 3) (L 22328 195 25);
 Hop (L 22325 174 2) (L 22326 193 28);
 Hop (L 22323 174 1) (L 22324 190 538);
 Hop (L 22322 174 0) (L 22322 174 0)];
[
 Hop (L 22295 145 7) (L 22296 395 32);
 Hop (L 22293 145 6) (L 22294 392 18);
 Hop (L 22291 145 5) (L 22292 390 36);
 Hop (L 22289 145 4) (L 22290 387 497);
 Hop (L 22287 145 3) (L 22288 385 172);
 Hop (L 22285 145 2) (L 22286 383 1020);
 Hop (L 22282 145 1) (L 22284 382 243);
 Hop (L 22280 145 0) (L 22281 380 760);
 Hop (L 22278 144 10) (L 22279 379 152);
 Hop (L 22276 144 9) (L 22277 377 75);
 Hop (L 22274 144 8) (L 22275 365 93);
 Hop (L 22272 144 7) (L 22273 360 433);
 Hop (L 22270 144 6) (L 22271 360 64);
 Hop (L 22268 144 5) (L 22269 359 66);
 Hop (L 22266 144 4) (L 22267 358 42);
 Hop (L 22264 144 3) (L 22265 357 216);
 Hop (L 22261 144 2) (L 22263 356 64);
 Hop (L 22259 144 1) (L 22260 355 172);
 Hop (L 22257 144 0) (L 22258 352 29);
 Hop (L 22255 143 10) (L 22256 348 122);
 Hop (L 22253 143 9) (L 22254 345 182);
 Hop (L 22251 143 8) (L 22252 342 271);
 Hop (L 22249 143 7) (L 22250 338 141);
 Hop (L 22247 143 6) (L 22248 332 113);
 Hop (L 22245 143 5) (L 22246 327 168);
 Hop (L 22243 143 4) (L 22244 323 833);
 Hop (L 22240 143 3) (L 22242 320 9);
 Hop (L 22238 143 2) (L 22239 312 115);
 Hop (L 22236 143 1) (L 22237 307 185);
 Hop (L 22234 143 0) (L 22235 304 258);
 Hop (L 22232 142 10) (L 22233 301 41);
 Hop (L 22230 142 9) (L 22231 296 785);
 Hop (L 22228 142 8) (L 22229 296 47);
 Hop (L 22226 142 7) (L 22227 294 16);
 Hop (L 22224 142 6) (L 22225 287 378);
 Hop (L 22222 142 5) (L 22223 286 400);
 Hop (L 22219 142 4) (L 22221 285 92);
 Hop (L 22217 142 3) (L 22218 279 489);
 Hop (L 22215 142 2) (L 22216 278 619);
 Hop (L 22213 142 1) (L 22214 277 12);
 Hop (L 22211 142 0) (L 22212 270 332);
 Hop (L 22209 141 10) (L 22210 269 437);
 Hop (L 22207 141 9) (L 22208 268 375);
 Hop (L 22205 141 8) (L 22206 268 14);
 Hop (L 22203 141 7) (L 22204 267 581);
 Hop (L 22201 141 6) (L 22202 265 10);
 Hop (L 22198 141 5) (L 22200 250 1030);
 Hop (L 22196 141 4) (L 22197 250 79);
 Hop (L 22194 141 3) (L 22195 247 106);
 Hop (L 22192 141 2) (L 22193 222 215);
 Hop (L 22190 141 1) (L 22191 218 232);
 Hop (L 22188 141 0) (L 22189 210 5);
 Hop (L 22186 140 11) (L 22187 197 289);
 Hop (L 22184 140 10) (L 22185 196 393);
 Hop (L 22182 140 9) (L 22183 195 26);
 Hop (L 22180 140 8) (L 22181 193 29);
 Hop (L 22177 140 7) (L 22179 190 539);
 Hop (L 22175 140 6) (L 22176 179 8);
 Hop (L 22173 140 5) (L 22174 163 203);
 Hop (L 22171 140 4) (L 22172 162 75);
 Hop (L 22169 140 3) (L 22170 161 126);
 Hop (L 22167 140 2) (L 22168 160 78);
 Hop (L 22165 140 1) (L 22166 156 1005);
 Hop (L 22164 140 0) (L 22164 140 0)]].
Definition route i:=nth i chains [].
Definition cache_pages:=[133;140;141;142;143;144;145;156;160;161;162;163;174;175;176;177;178;179;190;193;195;196;197;204;205;206;207;208;209;210;218;222;247;250;259;260;261;262;263;264;265;267;268;269;270;277;278;279;285;286;287;294;296;301;304;307;312;320;323;327;332;338;342;345;348;352;355;356;357;358;359;360;365;377;379;380;382;383;385;387;390;392;395;402;405;408;415;416;418;419;426;428;433;436;439;442;446;449;451;452;454]%nat.
Lemma cert : let f:=WbRobMask.cache cache_pages in
 forallb (fun i=>check f stored (take i) (route i)) (seq 0 4)=true.
Proof. apply (GprIqCache.sound [false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;true;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;true;false;false;true;false;true;true;true;false;false;false;false;false;false;true;true;true;true;true;true;true;false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;true;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true;false;true;true;true;true;false;false;false;false;false;false;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;true;false;true;false;false;false;false;true;false;false;true;false;false;true;false;false;false;false;true;false;false;false;false;false;false;false;true;false;false;true;false;false;false;true;false;false;false;false;true;false;false;false;false;false;true;false;false;false;true;false;false;true;false;false;true;false;false;false;true;false;false;true;true;true;true;true;true;false;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;true;false;true;true;false;true;true;false;true;false;true;false;false;true;false;true;false;false;true;false;false;false;false;false;false;true;false;false;true;false;false;true;false;false;false;false;false;false;true;true;false;true;true;false;false;false;false;false;false;true;false;true;false;false;false;false;true;false;false;true;false;false;true;false;false;true;false;false;false;true;false;false;true;false;true;true;false;true] cache_pages stored take route (seq 0 4)).
  vm_compute. reflexivity. Qed.
Lemma count i : (i<4)%nat -> List.length (route i)=64%nat.
Proof. intro I. do 4 (destruct i;[reflexivity|]);lia. Qed.
Lemma address i : (i<4)%nat -> arg i=id (top (route i)).
Proof. intro I. do 4 (destruct i;[reflexivity|]);lia. Qed.
Lemma read d st l i :
 observed d st -> (l<4)%nat -> owner st (take l) 64 i ->
 word st (arg l)=held st i.
Proof.
 intros H L V. rewrite (address _ L).
 pose proof (proj1 (forallb_forall _ _) cert l (proj2 (in_seq 4 0 l) ltac:(lia))) as C.
 exact (selected d st H _ _ _ i _ 64 C (count _ L) fields V).
Qed.
End NpcDeepLdIqRead.
