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
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutNpcNextGates HumaDutNpcNextExpect HumaDutNpcNextCarry
 HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb HumaDutSqNextFields
 HumaDutSqNextEntries HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.

From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout.
From Huma Require Import HumaDutStqFastTypeQPins.
Module StqFastTypeQIdCert.
Import StqUpdate StqFastTypeQIdLayout StqFastTypeQPins SqNextCert.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if eqop op op' then same a p && same b q else false
 | VExprUniOp p a,VExprUniOp q b => if unary p q then same a b else false
 | VExprCond a b c,VExprCond p q r => same a p && same b q && same c r
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition tags i:=nth i [(Pin 224859 475 316);(Pin 224901 475 318);(Pin 224942 475 320);(Pin 224984 475 322);(Pin 225026 475 324);(Pin 225069 475 326);(Pin 225110 475 328);(Pin 225153 475 330)] (Pin 0 0 0).
Definition data_pin i:=nth i [(Pin 224843 475 315);(Pin 224884 475 317);(Pin 224926 475 319);(Pin 224968 475 321);(Pin 225010 475 323);(Pin 225051 475 325);(Pin 225094 475 327);(Pin 225136 475 329)] (Pin 0 0 0).
Definition ms:=[[(Pin 279234 478 456);(Pin 279233 482 241);(Pin 279231 483 578);(Pin 279230 484 523);(Pin 279229 486 679);(Pin 279228 492 42);(Pin 279227 500 348);(Pin 279226 501 447)];
[(Pin 279142 478 455);(Pin 279141 482 240);(Pin 279140 483 577);(Pin 279138 484 522);(Pin 279137 486 678);(Pin 279136 492 41);(Pin 279135 500 347);(Pin 279134 501 446)];
[(Pin 279059 478 454);(Pin 279058 482 239);(Pin 279056 483 576);(Pin 279055 484 521);(Pin 279054 486 677);(Pin 279053 492 40);(Pin 279052 500 346);(Pin 279051 501 445)];
[(Pin 278832 478 453);(Pin 278831 482 238);(Pin 278830 483 575);(Pin 278829 484 520);(Pin 278828 486 676);(Pin 278827 492 39);(Pin 278826 500 345);(Pin 278825 501 444)];
[(Pin 278760 478 452);(Pin 278759 482 237);(Pin 278757 483 574);(Pin 278756 484 519);(Pin 278755 486 675);(Pin 278754 492 38);(Pin 278753 500 344);(Pin 278752 501 443)];
[(Pin 278688 478 451);(Pin 278687 482 236);(Pin 278686 483 573);(Pin 278685 484 518);(Pin 278683 486 674);(Pin 278682 492 37);(Pin 278681 500 343);(Pin 278680 501 442)];
[(Pin 278574 478 450);(Pin 278573 482 235);(Pin 278572 483 572);(Pin 278571 484 517);(Pin 278570 486 673);(Pin 278569 492 36);(Pin 278568 500 342);(Pin 278566 501 441)];
[(Pin 277767 478 449);(Pin 277766 482 234);(Pin 277765 483 571);(Pin 277764 484 516);(Pin 277763 486 672);(Pin 277762 492 35);(Pin 277761 500 341);(Pin 277759 501 440)];
[(Pin 277685 478 448);(Pin 277684 482 233);(Pin 277683 483 570);(Pin 277682 484 515);(Pin 277681 486 671);(Pin 277680 492 34);(Pin 277679 500 340);(Pin 277678 501 439)];
[(Pin 277602 478 447);(Pin 277601 482 232);(Pin 277600 483 569);(Pin 277599 484 514);(Pin 277598 486 670);(Pin 277597 492 33);(Pin 277596 500 339);(Pin 277595 501 438)];
[(Pin 277522 478 446);(Pin 277521 482 231);(Pin 277520 483 568);(Pin 277519 484 513);(Pin 277518 486 669);(Pin 277516 492 32);(Pin 277515 500 338);(Pin 277514 501 437)];
[(Pin 277422 478 445);(Pin 277421 482 230);(Pin 277419 483 567);(Pin 277418 484 512);(Pin 277417 486 668);(Pin 277416 492 31);(Pin 277415 500 337);(Pin 277414 501 436)];
[(Pin 277338 478 444);(Pin 277337 482 229);(Pin 277336 483 566);(Pin 277335 484 511);(Pin 277334 486 667);(Pin 277333 492 30);(Pin 277332 500 336);(Pin 277331 501 435)];
[(Pin 277249 478 443);(Pin 277248 482 228);(Pin 277247 483 565);(Pin 277246 484 510);(Pin 277245 486 666);(Pin 277244 492 29);(Pin 277243 500 335);(Pin 277242 501 434)];
[(Pin 277167 478 442);(Pin 277166 482 227);(Pin 277165 483 564);(Pin 277164 484 509);(Pin 277163 486 665);(Pin 277162 492 28);(Pin 277161 500 334);(Pin 277160 501 433)];
[(Pin 277089 478 441);(Pin 277088 482 226);(Pin 277087 483 563);(Pin 277086 484 508);(Pin 277085 486 664);(Pin 277084 492 27);(Pin 277083 500 333);(Pin 277082 501 432)];
[(Pin 277019 478 440);(Pin 277018 482 225);(Pin 277017 483 562);(Pin 277016 484 507);(Pin 277015 486 663);(Pin 277014 492 26);(Pin 277013 500 332);(Pin 277012 501 431)];
[(Pin 276912 478 439);(Pin 276911 482 224);(Pin 276910 483 561);(Pin 276909 484 506);(Pin 276908 486 662);(Pin 276907 492 25);(Pin 276906 500 331);(Pin 276905 501 430)];
[(Pin 276840 478 438);(Pin 276839 482 223);(Pin 276838 483 560);(Pin 276837 484 505);(Pin 276835 486 661);(Pin 276834 492 24);(Pin 276833 500 330);(Pin 276832 501 429)];
[(Pin 276760 478 437);(Pin 276759 482 222);(Pin 276757 483 559);(Pin 276756 484 504);(Pin 276755 486 660);(Pin 276754 492 23);(Pin 276753 500 329);(Pin 276752 501 428)];
[(Pin 276684 478 436);(Pin 276683 482 221);(Pin 276681 483 558);(Pin 276680 484 503);(Pin 276679 486 659);(Pin 276678 492 22);(Pin 276677 500 328);(Pin 276676 501 427)];
[(Pin 276558 478 435);(Pin 276557 482 220);(Pin 276555 483 557);(Pin 276554 484 502);(Pin 276553 486 658);(Pin 276552 492 21);(Pin 276551 500 327);(Pin 276550 501 426)];
[(Pin 276371 478 434);(Pin 276370 482 219);(Pin 276369 483 556);(Pin 276368 484 501);(Pin 276366 486 657);(Pin 276365 492 20);(Pin 276364 500 326);(Pin 276363 501 425)];
[(Pin 276200 478 433);(Pin 276199 482 218);(Pin 276198 483 555);(Pin 276197 484 500);(Pin 276196 486 656);(Pin 276195 492 19);(Pin 276194 500 325);(Pin 276193 501 424)];
[(Pin 276098 478 432);(Pin 276097 482 217);(Pin 276096 483 554);(Pin 276095 484 499);(Pin 276094 486 655);(Pin 276093 492 18);(Pin 276092 500 324);(Pin 276091 501 423)];
[(Pin 276030 478 431);(Pin 276029 482 216);(Pin 276028 483 553);(Pin 276027 484 498);(Pin 276026 486 654);(Pin 276025 492 17);(Pin 276024 500 323);(Pin 276023 501 422)];
[(Pin 275962 478 430);(Pin 275961 482 215);(Pin 275960 483 552);(Pin 275959 484 497);(Pin 275958 486 653);(Pin 275957 492 16);(Pin 275956 500 322);(Pin 275955 501 421)];
[(Pin 275894 478 429);(Pin 275893 482 214);(Pin 275892 483 551);(Pin 275891 484 496);(Pin 275890 486 652);(Pin 275889 492 15);(Pin 275888 500 321);(Pin 275887 501 420)];
[(Pin 275822 478 428);(Pin 275821 482 213);(Pin 275820 483 550);(Pin 275819 484 495);(Pin 275818 486 651);(Pin 275817 492 14);(Pin 275816 500 320);(Pin 275815 501 419)];
[(Pin 275749 478 427);(Pin 275748 482 212);(Pin 275747 483 549);(Pin 275746 484 494);(Pin 275745 486 650);(Pin 275744 492 13);(Pin 275743 500 319);(Pin 275742 501 418)];
[(Pin 275674 478 426);(Pin 275673 482 211);(Pin 275671 483 548);(Pin 275670 484 493);(Pin 275669 486 649);(Pin 275668 492 12);(Pin 275667 500 318);(Pin 275666 501 417)];
[(Pin 275602 478 425);(Pin 275601 482 210);(Pin 275600 483 547);(Pin 275599 484 492);(Pin 275598 486 648);(Pin 275597 492 11);(Pin 275596 500 317);(Pin 275595 501 416)];
[(Pin 275525 478 424);(Pin 275524 482 209);(Pin 275523 483 546);(Pin 275522 484 491);(Pin 275520 486 647);(Pin 275519 492 10);(Pin 275518 500 316);(Pin 275517 501 415)];
[(Pin 275451 478 423);(Pin 275450 482 208);(Pin 275449 483 545);(Pin 275448 484 490);(Pin 275447 486 646);(Pin 275446 492 9);(Pin 275445 500 315);(Pin 275444 501 414)];
[(Pin 275376 478 422);(Pin 275375 482 207);(Pin 275374 483 544);(Pin 275372 484 489);(Pin 275371 486 645);(Pin 275370 492 8);(Pin 275369 500 314);(Pin 275368 501 413)];
[(Pin 275299 478 421);(Pin 275298 482 206);(Pin 275296 483 543);(Pin 275295 484 488);(Pin 275294 486 644);(Pin 275293 492 7);(Pin 275292 500 313);(Pin 275291 501 412)];
[(Pin 275230 478 420);(Pin 275229 482 205);(Pin 275227 483 542);(Pin 275226 484 487);(Pin 275225 486 643);(Pin 275224 492 6);(Pin 275223 500 312);(Pin 275222 501 411)];
[(Pin 275153 478 419);(Pin 275151 482 204);(Pin 275150 483 541);(Pin 275149 484 486);(Pin 275148 486 642);(Pin 275147 492 5);(Pin 275146 500 311);(Pin 275145 501 410)];
[(Pin 275076 478 418);(Pin 275075 482 203);(Pin 275074 483 540);(Pin 275073 484 485);(Pin 275072 486 641);(Pin 275071 492 4);(Pin 275070 500 310);(Pin 275069 501 409)];
[(Pin 275005 478 417);(Pin 275004 482 202);(Pin 275003 483 539);(Pin 275000 484 484);(Pin 274999 486 640);(Pin 274998 492 3);(Pin 274997 500 309);(Pin 274996 501 408)];
[(Pin 274929 478 416);(Pin 274928 482 201);(Pin 274927 483 538);(Pin 274926 484 483);(Pin 274925 486 639);(Pin 274924 492 2);(Pin 274922 500 308);(Pin 274921 501 407)];
[(Pin 274855 478 415);(Pin 274854 482 200);(Pin 274853 483 537);(Pin 274852 484 482);(Pin 274851 486 638);(Pin 274850 492 1);(Pin 274849 500 307);(Pin 274848 501 406)];
[(Pin 274780 478 414);(Pin 274779 482 199);(Pin 274778 483 536);(Pin 274777 484 481);(Pin 274776 486 637);(Pin 274775 492 0);(Pin 274774 500 306);(Pin 274773 501 405)];
[(Pin 274706 478 413);(Pin 274705 482 198);(Pin 274704 483 535);(Pin 274703 484 480);(Pin 274701 486 636);(Pin 274700 491 453);(Pin 274699 500 305);(Pin 274698 501 404)];
[(Pin 274634 478 412);(Pin 274633 482 197);(Pin 274632 483 534);(Pin 274631 484 479);(Pin 274630 486 635);(Pin 274629 491 452);(Pin 274627 500 304);(Pin 274626 501 403)];
[(Pin 274561 478 411);(Pin 274560 482 196);(Pin 274559 483 533);(Pin 274558 484 478);(Pin 274557 486 634);(Pin 274556 491 451);(Pin 274555 500 303);(Pin 274554 501 402)];
[(Pin 274487 478 410);(Pin 274486 482 195);(Pin 274484 483 532);(Pin 274483 484 477);(Pin 274482 486 633);(Pin 274481 491 450);(Pin 274480 500 302);(Pin 274479 501 401)];
[(Pin 274415 478 409);(Pin 274414 482 194);(Pin 274413 483 531);(Pin 274412 484 476);(Pin 274411 486 632);(Pin 274410 491 449);(Pin 274409 500 301);(Pin 274408 501 400)];
[(Pin 274341 478 408);(Pin 274340 482 193);(Pin 274339 483 530);(Pin 274338 484 475);(Pin 274337 486 631);(Pin 274336 491 448);(Pin 274335 500 300);(Pin 274334 501 399)];
[(Pin 274268 478 407);(Pin 274267 482 192);(Pin 274266 483 529);(Pin 274265 484 474);(Pin 274264 486 630);(Pin 274263 491 447);(Pin 274261 500 299);(Pin 274260 501 398)];
[(Pin 274194 478 406);(Pin 274193 482 191);(Pin 274192 483 528);(Pin 274191 484 473);(Pin 274190 486 629);(Pin 274189 491 446);(Pin 274187 500 298);(Pin 274186 501 397)];
[(Pin 274120 478 405);(Pin 274119 482 190);(Pin 274118 483 527);(Pin 274117 484 472);(Pin 274116 486 628);(Pin 274114 491 445);(Pin 274113 500 297);(Pin 274112 501 396)];
[(Pin 274046 478 404);(Pin 274045 482 189);(Pin 274044 483 526);(Pin 274043 484 471);(Pin 274041 486 627);(Pin 274040 491 444);(Pin 274039 500 296);(Pin 274038 501 395)];
[(Pin 273965 478 403);(Pin 273964 482 188);(Pin 273963 483 525);(Pin 273962 484 470);(Pin 273961 486 626);(Pin 273960 491 443);(Pin 273959 500 295);(Pin 273957 501 394)];
[(Pin 273889 478 402);(Pin 273888 482 187);(Pin 273887 483 524);(Pin 273885 484 469);(Pin 273884 486 625);(Pin 273883 491 442);(Pin 273882 500 294);(Pin 273881 501 393)];
[(Pin 273813 478 401);(Pin 273812 482 186);(Pin 273811 483 523);(Pin 273810 484 468);(Pin 273809 486 624);(Pin 273808 491 441);(Pin 273807 500 293);(Pin 273806 501 392)];
[(Pin 273736 478 400);(Pin 273734 482 185);(Pin 273733 483 522);(Pin 273732 484 467);(Pin 273731 486 623);(Pin 273730 491 440);(Pin 273729 500 292);(Pin 273728 501 391)];
[(Pin 273660 478 399);(Pin 273659 482 184);(Pin 273658 483 521);(Pin 273657 484 466);(Pin 273656 486 622);(Pin 273655 491 439);(Pin 273654 500 291);(Pin 273652 501 390)];
[(Pin 273570 478 398);(Pin 273569 482 183);(Pin 273568 483 520);(Pin 273566 484 465);(Pin 273565 486 621);(Pin 273564 491 438);(Pin 273563 500 290);(Pin 273562 501 389)];
[(Pin 273491 478 397);(Pin 273490 482 182);(Pin 273489 483 519);(Pin 273488 484 464);(Pin 273487 486 620);(Pin 273485 491 437);(Pin 273484 500 289);(Pin 273483 501 388)];
[(Pin 360217 478 460);(Pin 360216 482 245);(Pin 360215 483 582);(Pin 360214 484 527);(Pin 360213 486 683);(Pin 360212 492 46);(Pin 360211 500 352);(Pin 360210 501 451)];
[(Pin 360145 478 459);(Pin 360144 482 244);(Pin 360143 483 581);(Pin 360141 484 526);(Pin 360140 486 682);(Pin 360139 492 45);(Pin 360138 500 351);(Pin 360137 501 450)];
[(Pin 360071 478 458);(Pin 360070 482 243);(Pin 360069 483 580);(Pin 360068 484 525);(Pin 360067 486 681);(Pin 360066 492 44);(Pin 360064 500 350);(Pin 360063 501 449)];
[(Pin 359992 478 457);(Pin 359991 482 242);(Pin 359990 483 579);(Pin 359989 484 524);(Pin 359988 486 680);(Pin 359987 492 43);(Pin 359986 500 349);(Pin 359983 501 448)]].
Definition m q i:=nth i (nth (Z.to_nat q) ms []) nilp.
Definition bus i:=join 44 43 (ref (req i))
 (join 43 35 (join 8 1 (slice (tags i) 12 5 7) (slice (tags i) 12 1 1))
   (join 35 3 (ref (data_pin i)) (RV.lit 3 0))).
Definition prev q i:=match i with O=>RV.lit 44 0 | S j=>ref (m q j) end.
Definition rhs q i:=VExprCond (ref (fst (ports q i))) (bus i) (prev q i).
Definition check (f:WbRobMask.lookup_fn) q i:=
 let p:=m q i in
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 44) && same x (RV.resize 44 (rhs q i))
 | _ => false end.
Definition tested f n:=let q:=Z.of_nat n in (id (m q 7)=?id (payload q)) && forallb (check f q) (seq 0 8).
Local Notation memo:=(WbRobMask.cache [478;482;483;484;486;491;492;500;501]%nat).
Lemma checked_all : (let f:=memo in forallb (tested f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked q : 0<=q<64 -> id (m q 7)=id (payload q) /\
 (forall i,(i<8)%nat -> drives (m q i) 44 (rhs q i)).
Proof.
 intro Q. pose proof checked_all as C. cbv zeta in C.
 apply forallb_forall with (x:=Z.to_nat q) in C;[|apply in_seq;lia].
 unfold tested in C. rewrite Z2Nat.id in C by lia. apply andb_true_iff in C as [A B].
 split;[now apply Z.eqb_eq|]. intros i I. apply forallb_forall with (x:=i) in B;[|apply in_seq;lia].
 unfold check in B. rewrite WbRobMask.cache_ok in B. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq in B. destruct B as [[-> ->] X]. now rewrite (sound _ _ X).
Qed.
Lemma pins i : (i<8)%nat -> at_pin (tags i) 12 /\ at_pin (data_pin i) 32.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End StqFastTypeQIdCert.
