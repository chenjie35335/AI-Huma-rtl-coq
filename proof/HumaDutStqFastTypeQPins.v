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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
Module StqFastTypeQPins.
Import SqNextCert.
Definition unary (x y:VUniOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if eqop op op' then same a p && same b q else false
 | VExprUniOp p a,VExprUniOp q b => if unary p q then same a b else false
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition check (f:WbRobMask.lookup_fn) p e :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 1) && same x (RV.resize 1 e)
 | _ => false end.
Lemma checked f p e : check f p e=true -> StqUpdate.route_eq f p 1 e.
Proof.
 unfold check,StqUpdate.route_eq. destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Definition nilp:=Pin 0 0 0.
Definition req i:=nth i [(Pin 224826 460 103);(Pin 224869 460 106);(Pin 224910 460 109);(Pin 224952 460 112);(Pin 224994 460 115);(Pin 225036 460 118);(Pin 225078 460 121);(Pin 225120 460 124)] nilp.
Definition ptr i:=nth i [(Pin 117274 56 66);(Pin 117278 465 401);(Pin 117281 468 189);(Pin 117285 471 243);(Pin 117288 473 500);(Pin 117292 475 468);(Pin 117295 478 590);(Pin 117300 482 247)] nilp.
Definition array := [[((Pin 115976 464 617),(Pin 115975 95 468));((Pin 115978 471 308),(Pin 115977 468 190));((Pin 115981 473 565),(Pin 115980 471 244));((Pin 115983 475 533),(Pin 115982 473 501));((Pin 115986 478 655),(Pin 115985 475 469));((Pin 115988 482 312),(Pin 115987 478 591));((Pin 115991 483 648),(Pin 115990 482 248));((Pin 115993 484 529),(Pin 115992 483 584))];
 [((Pin 115997 464 618),(Pin 115996 95 469));((Pin 116000 471 309),(Pin 115998 468 191));((Pin 116002 473 566),(Pin 116001 471 245));((Pin 116005 475 534),(Pin 116003 473 502));((Pin 116007 478 656),(Pin 116006 475 470));((Pin 116010 482 313),(Pin 116008 478 592));((Pin 116012 483 649),(Pin 116011 482 249));((Pin 116015 484 530),(Pin 116013 483 585))];
 [((Pin 116018 464 619),(Pin 116017 95 470));((Pin 116021 471 310),(Pin 116020 468 192));((Pin 116023 473 567),(Pin 116022 471 246));((Pin 116026 475 535),(Pin 116025 473 503));((Pin 116028 478 657),(Pin 116027 475 471));((Pin 116030 482 314),(Pin 116029 478 593));((Pin 116032 483 650),(Pin 116031 482 250));((Pin 116034 484 531),(Pin 116033 483 586))];
 [((Pin 116038 464 620),(Pin 116037 95 471));((Pin 116040 471 311),(Pin 116039 468 193));((Pin 116042 473 568),(Pin 116041 471 247));((Pin 116044 475 536),(Pin 116043 473 504));((Pin 116047 478 658),(Pin 116046 475 472));((Pin 116049 482 315),(Pin 116048 478 594));((Pin 116052 483 651),(Pin 116051 482 251));((Pin 116054 484 532),(Pin 116053 483 587))];
 [((Pin 116059 464 621),(Pin 116058 95 472));((Pin 116061 471 312),(Pin 116060 468 194));((Pin 116064 473 569),(Pin 116063 471 248));((Pin 116066 475 537),(Pin 116065 473 505));((Pin 116069 478 659),(Pin 116068 475 473));((Pin 116071 482 316),(Pin 116070 478 595));((Pin 116074 483 652),(Pin 116073 482 252));((Pin 116076 484 533),(Pin 116075 483 588))];
 [((Pin 116080 464 622),(Pin 116079 95 473));((Pin 116083 471 313),(Pin 116082 468 195));((Pin 116085 473 570),(Pin 116084 471 249));((Pin 116088 475 538),(Pin 116087 473 506));((Pin 116090 478 660),(Pin 116089 475 474));((Pin 116093 482 317),(Pin 116092 478 596));((Pin 116095 483 653),(Pin 116094 482 253));((Pin 116098 484 534),(Pin 116097 483 589))];
 [((Pin 116102 464 623),(Pin 116100 95 474));((Pin 116104 471 314),(Pin 116103 468 196));((Pin 116108 473 571),(Pin 116105 471 250));((Pin 116110 475 539),(Pin 116109 473 507));((Pin 116113 478 661),(Pin 116111 475 475));((Pin 116115 482 318),(Pin 116114 478 597));((Pin 116117 483 654),(Pin 116116 482 254));((Pin 116119 484 535),(Pin 116118 483 590))];
 [((Pin 116122 464 624),(Pin 116121 95 475));((Pin 116124 471 315),(Pin 116123 468 197));((Pin 116126 473 572),(Pin 116125 471 251));((Pin 116128 475 540),(Pin 116127 473 508));((Pin 116130 478 662),(Pin 116129 475 476));((Pin 116132 482 319),(Pin 116131 478 598));((Pin 116135 483 655),(Pin 116134 482 255));((Pin 116137 484 536),(Pin 116136 483 591))];
 [((Pin 116140 464 625),(Pin 116139 95 476));((Pin 116142 471 316),(Pin 116141 468 198));((Pin 116144 473 573),(Pin 116143 471 252));((Pin 116147 475 541),(Pin 116146 473 509));((Pin 116149 478 663),(Pin 116148 475 477));((Pin 116152 482 320),(Pin 116151 478 599));((Pin 116154 483 656),(Pin 116153 482 256));((Pin 116157 484 537),(Pin 116156 483 592))];
 [((Pin 116160 464 626),(Pin 116159 95 477));((Pin 116163 471 317),(Pin 116162 468 199));((Pin 116165 473 574),(Pin 116164 471 253));((Pin 116168 475 542),(Pin 116167 473 510));((Pin 116170 478 664),(Pin 116169 475 478));((Pin 116173 482 321),(Pin 116172 478 600));((Pin 116175 483 657),(Pin 116174 482 257));((Pin 116178 484 538),(Pin 116177 483 593))];
 [((Pin 116182 464 627),(Pin 116181 95 478));((Pin 116184 471 318),(Pin 116183 468 200));((Pin 116187 473 575),(Pin 116186 471 254));((Pin 116189 475 543),(Pin 116188 473 511));((Pin 116192 478 665),(Pin 116191 475 479));((Pin 116194 482 322),(Pin 116193 478 601));((Pin 116197 483 658),(Pin 116196 482 258));((Pin 116199 484 539),(Pin 116198 483 594))];
 [((Pin 116204 464 628),(Pin 116203 95 479));((Pin 116207 471 319),(Pin 116205 468 201));((Pin 116209 473 576),(Pin 116208 471 255));((Pin 116212 475 544),(Pin 116210 473 512));((Pin 116214 478 666),(Pin 116213 475 480));((Pin 116217 482 323),(Pin 116215 478 602));((Pin 116219 483 659),(Pin 116218 482 259));((Pin 116222 484 540),(Pin 116220 483 595))];
 [((Pin 116225 464 629),(Pin 116224 95 480));((Pin 116227 471 320),(Pin 116226 468 202));((Pin 116229 473 577),(Pin 116228 471 256));((Pin 116231 475 545),(Pin 116230 473 513));((Pin 116233 478 667),(Pin 116232 475 481));((Pin 116236 482 324),(Pin 116235 478 603));((Pin 116238 483 660),(Pin 116237 482 260));((Pin 116240 484 541),(Pin 116239 483 596))];
 [((Pin 116244 464 630),(Pin 116243 95 481));((Pin 116246 471 321),(Pin 116245 468 203));((Pin 116250 473 578),(Pin 116249 471 257));((Pin 116252 475 546),(Pin 116251 473 514));((Pin 116255 478 668),(Pin 116254 475 482));((Pin 116257 482 325),(Pin 116256 478 604));((Pin 116260 483 661),(Pin 116259 482 261));((Pin 116262 484 542),(Pin 116261 483 597))];
 [((Pin 116266 464 631),(Pin 116265 95 482));((Pin 116268 471 322),(Pin 116267 468 204));((Pin 116271 473 579),(Pin 116270 471 258));((Pin 116273 475 547),(Pin 116272 473 515));((Pin 116276 478 669),(Pin 116275 475 483));((Pin 116278 482 326),(Pin 116277 478 605));((Pin 116281 483 662),(Pin 116280 482 262));((Pin 116283 484 543),(Pin 116282 483 598))];
 [((Pin 116287 464 632),(Pin 116286 95 483));((Pin 116290 471 323),(Pin 116289 468 205));((Pin 116292 473 580),(Pin 116291 471 259));((Pin 116295 475 548),(Pin 116294 473 516));((Pin 116297 478 670),(Pin 116296 475 484));((Pin 116301 482 327),(Pin 116300 478 606));((Pin 116303 483 663),(Pin 116302 482 263));((Pin 116306 484 544),(Pin 116305 483 599))];
 [((Pin 116310 464 633),(Pin 116308 95 484));((Pin 116312 471 324),(Pin 116311 468 206));((Pin 116314 473 581),(Pin 116313 471 260));((Pin 116316 475 549),(Pin 116315 473 517));((Pin 116318 478 671),(Pin 116317 475 485));((Pin 116320 482 328),(Pin 116319 478 607));((Pin 116322 483 664),(Pin 116321 482 264));((Pin 116324 484 545),(Pin 116323 483 600))];
 [((Pin 116327 464 634),(Pin 116326 95 485));((Pin 116329 471 325),(Pin 116328 468 207));((Pin 116332 473 582),(Pin 116331 471 261));((Pin 116334 475 550),(Pin 116333 473 518));((Pin 116336 478 672),(Pin 116335 475 486));((Pin 116338 482 329),(Pin 116337 478 608));((Pin 116340 483 665),(Pin 116339 482 265));((Pin 116342 484 546),(Pin 116341 483 601))];
 [((Pin 116346 464 635),(Pin 116345 95 486));((Pin 116349 471 326),(Pin 116348 468 208));((Pin 116351 473 583),(Pin 116350 471 262));((Pin 116354 475 551),(Pin 116353 473 519));((Pin 116356 478 673),(Pin 116355 475 487));((Pin 116359 482 330),(Pin 116358 478 609));((Pin 116361 483 666),(Pin 116360 482 266));((Pin 116364 484 547),(Pin 116363 483 602))];
 [((Pin 116367 464 636),(Pin 116366 95 487));((Pin 116370 471 327),(Pin 116369 468 209));((Pin 116372 473 584),(Pin 116371 471 263));((Pin 116375 475 552),(Pin 116374 473 520));((Pin 116377 478 674),(Pin 116376 475 488));((Pin 116380 482 331),(Pin 116379 478 610));((Pin 116382 483 667),(Pin 116381 482 267));((Pin 116385 484 548),(Pin 116384 483 603))];
 [((Pin 116389 464 637),(Pin 116388 95 488));((Pin 116391 471 328),(Pin 116390 468 210));((Pin 116394 473 585),(Pin 116393 471 264));((Pin 116396 475 553),(Pin 116395 473 521));((Pin 116399 478 675),(Pin 116398 475 489));((Pin 116401 482 332),(Pin 116400 478 611));((Pin 116404 483 668),(Pin 116403 482 268));((Pin 116406 484 549),(Pin 116405 483 604))];
 [((Pin 116410 464 638),(Pin 116409 95 489));((Pin 116413 471 329),(Pin 116411 468 211));((Pin 116415 473 586),(Pin 116414 471 265));((Pin 116418 475 554),(Pin 116416 473 522));((Pin 116420 478 676),(Pin 116419 475 490));((Pin 116422 482 333),(Pin 116421 478 612));((Pin 116424 483 669),(Pin 116423 482 269));((Pin 116426 484 550),(Pin 116425 483 605))];
 [((Pin 116429 464 639),(Pin 116428 95 490));((Pin 116432 471 330),(Pin 116431 468 212));((Pin 116434 473 587),(Pin 116433 471 266));((Pin 116436 475 555),(Pin 116435 473 523));((Pin 116438 478 677),(Pin 116437 475 491));((Pin 116442 482 334),(Pin 116441 478 613));((Pin 116444 483 670),(Pin 116443 482 270));((Pin 116447 484 551),(Pin 116446 483 606))];
 [((Pin 116451 464 640),(Pin 116450 95 491));((Pin 116453 471 331),(Pin 116452 468 213));((Pin 116456 473 588),(Pin 116455 471 267));((Pin 116458 475 556),(Pin 116457 473 524));((Pin 116461 478 678),(Pin 116460 475 492));((Pin 116463 482 335),(Pin 116462 478 614));((Pin 116466 483 671),(Pin 116465 482 271));((Pin 116468 484 552),(Pin 116467 483 607))];
 [((Pin 116472 464 641),(Pin 116471 95 492));((Pin 116474 471 332),(Pin 116473 468 214));((Pin 116477 473 589),(Pin 116476 471 268));((Pin 116479 475 557),(Pin 116478 473 525));((Pin 116482 478 679),(Pin 116481 475 493));((Pin 116484 482 336),(Pin 116483 478 615));((Pin 116487 483 672),(Pin 116486 482 272));((Pin 116489 484 553),(Pin 116488 483 608))];
 [((Pin 116494 464 642),(Pin 116493 95 493));((Pin 116497 471 333),(Pin 116496 468 215));((Pin 116499 473 590),(Pin 116498 471 269));((Pin 116502 475 558),(Pin 116501 473 526));((Pin 116504 478 680),(Pin 116503 475 494));((Pin 116507 482 337),(Pin 116506 478 616));((Pin 116509 483 673),(Pin 116508 482 273));((Pin 116511 484 554),(Pin 116510 483 609))];
 [((Pin 116514 464 643),(Pin 116513 95 494));((Pin 116516 471 334),(Pin 116515 468 216));((Pin 116518 473 591),(Pin 116517 471 270));((Pin 116520 475 559),(Pin 116519 473 527));((Pin 116522 478 681),(Pin 116521 475 495));((Pin 116524 482 338),(Pin 116523 478 617));((Pin 116527 483 674),(Pin 116525 482 274));((Pin 116529 484 555),(Pin 116528 483 610))];
 [((Pin 116532 464 644),(Pin 116531 95 495));((Pin 116534 471 335),(Pin 116533 468 217));((Pin 116536 473 592),(Pin 116535 471 271));((Pin 116538 475 560),(Pin 116537 473 528));((Pin 116541 478 682),(Pin 116540 475 496));((Pin 116543 482 339),(Pin 116542 478 618));((Pin 116546 483 675),(Pin 116545 482 275));((Pin 116548 484 556),(Pin 116547 483 611))];
 [((Pin 116552 464 645),(Pin 116551 95 496));((Pin 116555 471 336),(Pin 116554 468 218));((Pin 116557 473 593),(Pin 116556 471 272));((Pin 116560 475 561),(Pin 116559 473 529));((Pin 116562 478 683),(Pin 116561 475 497));((Pin 116565 482 340),(Pin 116564 478 619));((Pin 116567 483 676),(Pin 116566 482 276));((Pin 116570 484 557),(Pin 116569 483 612))];
 [((Pin 116573 464 646),(Pin 116572 95 497));((Pin 116576 471 337),(Pin 116575 468 219));((Pin 116578 473 594),(Pin 116577 471 273));((Pin 116581 475 562),(Pin 116580 473 530));((Pin 116583 478 684),(Pin 116582 475 498));((Pin 116586 482 341),(Pin 116585 478 620));((Pin 116588 483 677),(Pin 116587 482 277));((Pin 116591 484 558),(Pin 116590 483 613))];
 [((Pin 116595 464 647),(Pin 116594 95 498));((Pin 116597 471 338),(Pin 116596 468 220));((Pin 116600 473 595),(Pin 116599 471 274));((Pin 116602 475 563),(Pin 116601 473 531));((Pin 116605 478 685),(Pin 116604 475 499));((Pin 116607 482 342),(Pin 116606 478 621));((Pin 116610 483 678),(Pin 116609 482 278));((Pin 116612 484 559),(Pin 116611 483 614))];
 [((Pin 116616 464 648),(Pin 116615 95 499));((Pin 116618 471 339),(Pin 116617 468 221));((Pin 116620 473 596),(Pin 116619 471 275));((Pin 116622 475 564),(Pin 116621 473 532));((Pin 116624 478 686),(Pin 116623 475 500));((Pin 116627 482 343),(Pin 116625 478 622));((Pin 116629 483 679),(Pin 116628 482 279));((Pin 116632 484 560),(Pin 116630 483 615))];
 [((Pin 116635 464 649),(Pin 116634 95 500));((Pin 116638 471 340),(Pin 116637 468 222));((Pin 116640 473 597),(Pin 116639 471 276));((Pin 116643 475 565),(Pin 116642 473 533));((Pin 116645 478 687),(Pin 116644 475 501));((Pin 116648 482 344),(Pin 116647 478 623));((Pin 116650 483 680),(Pin 116649 482 280));((Pin 116653 484 561),(Pin 116652 483 616))];
 [((Pin 116657 464 650),(Pin 116656 95 501));((Pin 116659 471 341),(Pin 116658 468 223));((Pin 116662 473 598),(Pin 116661 471 277));((Pin 116664 475 566),(Pin 116663 473 534));((Pin 116667 478 688),(Pin 116666 475 502));((Pin 116669 482 345),(Pin 116668 478 624));((Pin 116672 483 681),(Pin 116671 482 281));((Pin 116674 484 562),(Pin 116673 483 617))];
 [((Pin 116678 464 651),(Pin 116677 95 502));((Pin 116680 471 342),(Pin 116679 468 224));((Pin 116685 473 599),(Pin 116684 471 278));((Pin 116687 475 567),(Pin 116686 473 535));((Pin 116690 478 689),(Pin 116689 475 503));((Pin 116692 482 346),(Pin 116691 478 625));((Pin 116695 483 682),(Pin 116694 482 282));((Pin 116697 484 563),(Pin 116696 483 618))];
 [((Pin 116701 464 652),(Pin 116700 95 503));((Pin 116704 471 343),(Pin 116703 468 225));((Pin 116706 473 600),(Pin 116705 471 279));((Pin 116708 475 568),(Pin 116707 473 536));((Pin 116710 478 690),(Pin 116709 475 504));((Pin 116712 482 347),(Pin 116711 478 626));((Pin 116714 483 683),(Pin 116713 482 283));((Pin 116716 484 564),(Pin 116715 483 619))];
 [((Pin 116719 464 653),(Pin 116718 95 504));((Pin 116721 471 344),(Pin 116720 468 226));((Pin 116724 473 601),(Pin 116722 471 280));((Pin 116726 475 569),(Pin 116725 473 537));((Pin 116728 478 691),(Pin 116727 475 505));((Pin 116730 482 348),(Pin 116729 478 627));((Pin 116732 483 684),(Pin 116731 482 284));((Pin 116734 484 565),(Pin 116733 483 620))];
 [((Pin 116738 464 654),(Pin 116737 95 505));((Pin 116740 471 345),(Pin 116739 468 227));((Pin 116743 473 602),(Pin 116742 471 281));((Pin 116745 475 570),(Pin 116744 473 538));((Pin 116748 478 692),(Pin 116747 475 506));((Pin 116750 482 349),(Pin 116749 478 628));((Pin 116753 483 685),(Pin 116752 482 285));((Pin 116755 484 566),(Pin 116754 483 621))];
 [((Pin 116759 464 655),(Pin 116758 95 506));((Pin 116762 471 346),(Pin 116761 468 228));((Pin 116764 473 603),(Pin 116763 471 282));((Pin 116767 475 571),(Pin 116766 473 539));((Pin 116769 478 693),(Pin 116768 475 507));((Pin 116772 482 350),(Pin 116771 478 629));((Pin 116774 483 686),(Pin 116773 482 286));((Pin 116777 484 567),(Pin 116776 483 622))];
 [((Pin 116780 464 656),(Pin 116779 95 507));((Pin 116783 471 347),(Pin 116782 468 229));((Pin 116785 473 604),(Pin 116784 471 283));((Pin 116788 475 572),(Pin 116787 473 540));((Pin 116790 478 694),(Pin 116789 475 508));((Pin 116793 482 351),(Pin 116792 478 630));((Pin 116795 483 687),(Pin 116794 482 287));((Pin 116798 484 568),(Pin 116797 483 623))];
 [((Pin 116802 464 657),(Pin 116801 95 508));((Pin 116804 471 348),(Pin 116803 468 230));((Pin 116807 473 605),(Pin 116806 471 284));((Pin 116809 475 573),(Pin 116808 473 541));((Pin 116812 478 695),(Pin 116811 475 509));((Pin 116814 482 352),(Pin 116813 478 631));((Pin 116816 483 688),(Pin 116815 482 288));((Pin 116818 484 569),(Pin 116817 483 624))];
 [((Pin 116821 464 658),(Pin 116820 95 509));((Pin 116824 471 349),(Pin 116822 468 231));((Pin 116826 473 606),(Pin 116825 471 285));((Pin 116828 475 574),(Pin 116827 473 542));((Pin 116830 478 696),(Pin 116829 475 510));((Pin 116833 482 353),(Pin 116831 478 632));((Pin 116835 483 689),(Pin 116834 482 289));((Pin 116838 484 570),(Pin 116836 483 625))];
 [((Pin 116841 464 659),(Pin 116840 95 510));((Pin 116844 471 350),(Pin 116843 468 232));((Pin 116846 473 607),(Pin 116845 471 286));((Pin 116849 475 575),(Pin 116848 473 543));((Pin 116851 478 697),(Pin 116850 475 511));((Pin 116854 482 354),(Pin 116853 478 633));((Pin 116856 483 690),(Pin 116855 482 290));((Pin 116859 484 571),(Pin 116858 483 626))];
 [((Pin 116863 464 660),(Pin 116862 95 511));((Pin 116865 471 351),(Pin 116864 468 233));((Pin 116868 473 608),(Pin 116867 471 287));((Pin 116870 475 576),(Pin 116869 473 544));((Pin 116873 478 698),(Pin 116872 475 512));((Pin 116875 482 355),(Pin 116874 478 634));((Pin 116878 483 691),(Pin 116877 482 291));((Pin 116880 484 572),(Pin 116879 483 627))];
 [((Pin 116884 464 661),(Pin 116883 95 512));((Pin 116886 471 352),(Pin 116885 468 234));((Pin 116889 473 609),(Pin 116888 471 288));((Pin 116891 475 577),(Pin 116890 473 545));((Pin 116894 478 699),(Pin 116893 475 513));((Pin 116896 482 356),(Pin 116895 478 635));((Pin 116899 483 692),(Pin 116898 482 292));((Pin 116901 484 573),(Pin 116900 483 628))];
 [((Pin 116904 464 662),(Pin 116903 95 513));((Pin 116906 471 353),(Pin 116905 468 235));((Pin 116908 473 610),(Pin 116907 471 289));((Pin 116910 475 578),(Pin 116909 473 546));((Pin 116912 478 700),(Pin 116911 475 514));((Pin 116914 482 357),(Pin 116913 478 636));((Pin 116916 483 693),(Pin 116915 482 293));((Pin 116919 484 574),(Pin 116918 483 629))];
 [((Pin 116922 464 663),(Pin 116921 95 514));((Pin 116924 471 354),(Pin 116923 468 236));((Pin 116926 473 611),(Pin 116925 471 290));((Pin 116928 475 579),(Pin 116927 473 547));((Pin 116931 478 701),(Pin 116929 475 515));((Pin 116933 482 358),(Pin 116932 478 637));((Pin 116936 483 694),(Pin 116934 482 294));((Pin 116938 484 575),(Pin 116937 483 630))];
 [((Pin 116942 464 664),(Pin 116941 95 515));((Pin 116944 471 355),(Pin 116943 468 237));((Pin 116947 473 612),(Pin 116946 471 291));((Pin 116949 475 580),(Pin 116948 473 548));((Pin 116952 478 702),(Pin 116951 475 516));((Pin 116954 482 359),(Pin 116953 478 638));((Pin 116957 483 695),(Pin 116956 482 295));((Pin 116959 484 576),(Pin 116958 483 631))];
 [((Pin 116963 464 665),(Pin 116962 95 516));((Pin 116966 471 356),(Pin 116965 468 238));((Pin 116968 473 613),(Pin 116967 471 292));((Pin 116971 475 581),(Pin 116970 473 549));((Pin 116973 478 703),(Pin 116972 475 517));((Pin 116976 482 360),(Pin 116975 478 639));((Pin 116978 483 696),(Pin 116977 482 296));((Pin 116981 484 577),(Pin 116980 483 632))];
 [((Pin 116984 464 666),(Pin 116983 95 517));((Pin 116987 471 357),(Pin 116986 468 239));((Pin 116989 473 614),(Pin 116988 471 293));((Pin 116992 475 582),(Pin 116991 473 550));((Pin 116994 478 704),(Pin 116993 475 518));((Pin 116997 482 361),(Pin 116996 478 640));((Pin 116999 483 697),(Pin 116998 482 297));((Pin 117002 484 578),(Pin 117001 483 633))];
 [((Pin 117006 464 667),(Pin 117005 95 518));((Pin 117008 471 358),(Pin 117007 468 240));((Pin 117010 473 615),(Pin 117009 471 294));((Pin 117012 475 583),(Pin 117011 473 551));((Pin 117015 478 705),(Pin 117014 475 519));((Pin 117017 482 362),(Pin 117016 478 641));((Pin 117020 483 698),(Pin 117019 482 298));((Pin 117022 484 579),(Pin 117021 483 634))];
 [((Pin 117025 464 668),(Pin 117024 95 519));((Pin 117028 471 359),(Pin 117026 468 241));((Pin 117030 473 616),(Pin 117029 471 295));((Pin 117033 475 584),(Pin 117031 473 552));((Pin 117035 478 706),(Pin 117034 475 520));((Pin 117038 482 363),(Pin 117036 478 642));((Pin 117040 483 699),(Pin 117039 482 299));((Pin 117043 484 580),(Pin 117041 483 635))];
 [((Pin 117046 464 669),(Pin 117045 95 520));((Pin 117049 471 360),(Pin 117048 468 242));((Pin 117051 473 617),(Pin 117050 471 296));((Pin 117054 475 585),(Pin 117053 473 553));((Pin 117056 478 707),(Pin 117055 475 521));((Pin 117059 482 364),(Pin 117058 478 643));((Pin 117061 483 700),(Pin 117060 482 300));((Pin 117065 484 581),(Pin 117064 483 636))];
 [((Pin 117069 464 670),(Pin 117068 95 521));((Pin 117071 471 361),(Pin 117070 468 243));((Pin 117074 473 618),(Pin 117073 471 297));((Pin 117076 475 586),(Pin 117075 473 554));((Pin 117079 478 708),(Pin 117078 475 522));((Pin 117081 482 365),(Pin 117080 478 644));((Pin 117084 483 701),(Pin 117083 482 301));((Pin 117086 484 582),(Pin 117085 483 637))];
 [((Pin 117090 464 671),(Pin 117089 95 522));((Pin 117092 471 362),(Pin 117091 468 244));((Pin 117095 473 619),(Pin 117094 471 298));((Pin 117097 475 587),(Pin 117096 473 555));((Pin 117099 478 709),(Pin 117098 475 523));((Pin 117101 482 366),(Pin 117100 478 645));((Pin 117103 483 702),(Pin 117102 482 302));((Pin 117105 484 583),(Pin 117104 483 638))];
 [((Pin 117108 464 672),(Pin 117107 95 523));((Pin 117111 471 363),(Pin 117110 468 245));((Pin 117113 473 620),(Pin 117112 471 299));((Pin 117116 475 588),(Pin 117115 473 556));((Pin 117118 478 710),(Pin 117117 475 524));((Pin 117120 482 367),(Pin 117119 478 646));((Pin 117122 483 703),(Pin 117121 482 303));((Pin 117124 484 584),(Pin 117123 483 639))];
 [((Pin 117128 464 673),(Pin 117126 95 524));((Pin 117130 471 364),(Pin 117129 468 246));((Pin 117133 473 621),(Pin 117131 471 300));((Pin 117135 475 589),(Pin 117134 473 557));((Pin 117138 478 711),(Pin 117136 475 525));((Pin 117140 482 368),(Pin 117139 478 647));((Pin 117143 483 704),(Pin 117141 482 304));((Pin 117145 484 585),(Pin 117144 483 640))];
 [((Pin 117149 464 674),(Pin 117148 95 525));((Pin 117151 471 365),(Pin 117150 468 247));((Pin 117154 473 622),(Pin 117153 471 301));((Pin 117156 475 590),(Pin 117155 473 558));((Pin 117160 478 712),(Pin 117159 475 526));((Pin 117162 482 369),(Pin 117161 478 648));((Pin 117165 483 705),(Pin 117164 482 305));((Pin 117167 484 586),(Pin 117166 483 641))];
 [((Pin 117171 464 675),(Pin 117170 95 526));((Pin 117174 471 366),(Pin 117173 468 248));((Pin 117176 473 623),(Pin 117175 471 302));((Pin 117179 475 591),(Pin 117178 473 559));((Pin 117181 478 713),(Pin 117180 475 527));((Pin 117184 482 370),(Pin 117183 478 649));((Pin 117186 483 706),(Pin 117185 482 306));((Pin 117189 484 587),(Pin 117188 483 642))];
 [((Pin 117192 464 676),(Pin 117191 95 527));((Pin 117195 471 367),(Pin 117194 468 249));((Pin 117197 473 624),(Pin 117196 471 303));((Pin 117200 475 592),(Pin 117199 473 560));((Pin 117202 478 714),(Pin 117201 475 528));((Pin 117205 482 371),(Pin 117204 478 650));((Pin 117207 483 707),(Pin 117206 482 307));((Pin 117209 484 588),(Pin 117208 483 643))];
 [((Pin 117212 464 677),(Pin 117211 95 528));((Pin 117214 471 368),(Pin 117213 468 250));((Pin 117217 473 625),(Pin 117216 471 304));((Pin 117219 475 593),(Pin 117218 473 561));((Pin 117221 478 715),(Pin 117220 475 529));((Pin 117223 482 372),(Pin 117222 478 651));((Pin 117226 483 708),(Pin 117225 482 308));((Pin 117228 484 589),(Pin 117227 483 644))];
 [((Pin 117232 464 678),(Pin 117231 95 529));((Pin 117235 471 369),(Pin 117233 468 251));((Pin 117237 473 626),(Pin 117236 471 305));((Pin 117240 475 594),(Pin 117238 473 562));((Pin 117242 478 716),(Pin 117241 475 530));((Pin 117245 482 373),(Pin 117243 478 652));((Pin 117247 483 709),(Pin 117246 482 309));((Pin 117250 484 590),(Pin 117248 483 645))];
 [((Pin 117253 464 679),(Pin 117252 95 530));((Pin 117257 471 370),(Pin 117256 468 252));((Pin 117259 473 627),(Pin 117258 471 306));((Pin 117262 475 595),(Pin 117261 473 563));((Pin 117264 478 717),(Pin 117263 475 531));((Pin 117267 482 374),(Pin 117266 478 653));((Pin 117269 483 710),(Pin 117268 482 310));((Pin 117272 484 591),(Pin 117271 483 646))];
 [((Pin 117277 464 680),(Pin 117276 95 531));((Pin 117280 471 371),(Pin 117279 468 253));((Pin 117284 473 628),(Pin 117283 471 307));((Pin 117287 475 596),(Pin 117286 473 564));((Pin 117291 478 718),(Pin 117290 475 532));((Pin 117294 482 375),(Pin 117293 478 654));((Pin 117298 483 711),(Pin 117297 482 311));((Pin 117302 484 592),(Pin 117301 483 647))]].
Definition ports q i:=nth i (nth (Z.to_nat q) array []) (nilp,nilp).
Definition test q i:= if q =? 0 then VExprUniOp VUniNot (ref (ptr i))
 else VExprBinOp VBinEq (ref (ptr i)) (RV.lit 6 q).
Definition combine q i:=VExprBinOp VBinLAnd (ref (req i)) (ref (snd (ports q i))).
Definition pack8 (p:nat->pin) :=
 let b i:=ref (p i) in
 let pair i:=join 2 1 (b (S i)) (b i) in
 let four i:=join 4 2 (pair (S(S i))) (pair i) in join 8 4 (four 4%nat) (four O).
Definition mask q:=VExprUniOp VUniOr (pack8 (fun i=>fst (ports q i))).
Definition valid f n :=
 let q:=Z.of_nat n in
 check f (StqUpdate.alloc (StqUpdate.port_at q)) (mask q) &&
 forallb (fun i=>check f (fst (ports q i)) (combine q i) &&
 check f (snd (ports q i)) (test q i)) (seq 0 8).
Definition pages:= [95;464;468;471;473;475;478;482;483;484;486]%nat.
Lemma all_valid : (let f:= WbRobMask.cache pages in forallb (valid f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check_ok p e: check (WbRobMask.cache pages) p e=true -> drives p 1 e.
Proof. intro C. apply checked in C. unfold StqUpdate.route_eq in C. rewrite WbRobMask.cache_ok in C. exact C. Qed.
Lemma valid_at q : 0<=q<64 ->
 drives (StqUpdate.alloc (StqUpdate.port_at q)) 1 (mask q) /\
 forall i, (i<8)%nat -> drives (fst (ports q i)) 1 (combine q i) /\ drives (snd (ports q i)) 1 (test q i).
Proof.
 intro Q. pose proof all_valid as C. cbv zeta in C.
 apply forallb_forall with (x:=Z.to_nat q) in C;[|apply in_seq;lia].
 unfold valid in C. rewrite Z2Nat.id in C by lia. apply andb_true_iff in C as [A B].
 split;[exact (check_ok _ _ A)|]. intros i I. apply forallb_forall with (x:=i) in B;[|apply in_seq;lia].
 apply andb_true_iff in B as [D E]. exact (conj (check_ok _ _ D) (check_ok _ _ E)).
Qed.
End StqFastTypeQPins.
