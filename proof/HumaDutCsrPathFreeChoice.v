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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
Module CsrPathFreeChoice.
Import StateNextPriority.
Definition rows:=[
 [L 218519 531 612;L 218521 531 646;L 218523 531 680;L 218525 531 714;L 218527 531 748;L 218529 531 782;L 218531 531 816;L 218533 532 9;L 218535 538 89;L 218534 535 240];
 [L 218555 531 613;L 218557 531 647;L 218559 531 681;L 218561 531 715;L 218563 531 749;L 218565 531 783;L 218567 531 817;L 218569 532 10;L 218571 538 90;L 218570 535 242];
 [L 218591 531 614;L 218593 531 648;L 218595 531 682;L 218597 531 716;L 218599 531 750;L 218601 531 784;L 218603 531 818;L 218605 532 11;L 218607 538 91;L 218606 535 244];
 [L 218628 531 615;L 218630 531 649;L 218632 531 683;L 218634 531 717;L 218636 531 751;L 218638 531 785;L 218640 531 819;L 218642 532 12;L 218644 538 92;L 218643 535 246];
 [L 218664 531 616;L 218666 531 650;L 218668 531 684;L 218670 531 718;L 218672 531 752;L 218674 531 786;L 218677 531 820;L 218679 532 13;L 218681 538 93;L 218680 535 248];
 [L 218701 531 617;L 218703 531 651;L 218705 531 685;L 218707 531 719;L 218709 531 753;L 218711 531 787;L 218713 531 821;L 218715 532 14;L 218717 538 94;L 218716 535 250];
 [L 218737 531 618;L 218739 531 652;L 218741 531 686;L 218743 531 720;L 218745 531 754;L 218747 531 788;L 218749 531 822;L 218751 532 15;L 218753 538 95;L 218752 535 252];
 [L 218773 531 619;L 218775 531 653;L 218777 531 687;L 218779 531 721;L 218781 531 755;L 218783 531 789;L 218785 531 823;L 218787 532 16;L 218789 538 96;L 218788 535 254];
 [L 218809 531 620;L 218811 531 654;L 218813 531 688;L 218815 531 722;L 218817 531 756;L 218819 531 790;L 218821 531 824;L 218823 532 17;L 218825 538 97;L 218824 535 256];
 [L 218845 531 621;L 218847 531 655;L 218849 531 689;L 218851 531 723;L 218853 531 757;L 218855 531 791;L 218857 531 825;L 218859 532 18;L 218861 538 98;L 218860 535 258];
 [L 218881 531 622;L 218883 531 656;L 218885 531 690;L 218887 531 724;L 218889 531 758;L 218891 531 792;L 218893 531 826;L 218895 532 19;L 218897 538 99;L 218896 535 260];
 [L 218917 531 623;L 218919 531 657;L 218921 531 691;L 218923 531 725;L 218925 531 759;L 218927 531 793;L 218929 531 827;L 218931 532 20;L 218933 538 100;L 218932 535 262];
 [L 218953 531 624;L 218955 531 658;L 218957 531 692;L 218959 531 726;L 218961 531 760;L 218963 531 794;L 218965 531 828;L 218967 532 21;L 218969 538 101;L 218968 535 264];
 [L 218989 531 625;L 218991 531 659;L 218993 531 693;L 218995 531 727;L 218997 531 761;L 218999 531 795;L 219001 531 829;L 219003 532 22;L 219005 538 102;L 219004 535 266];
 [L 219025 531 626;L 219027 531 660;L 219029 531 694;L 219031 531 728;L 219033 531 762;L 219035 531 796;L 219037 531 830;L 219039 532 23;L 219041 538 103;L 219040 535 268];
 [L 219062 531 627;L 219064 531 661;L 219066 531 695;L 219068 531 729;L 219070 531 763;L 219072 531 797;L 219074 531 831;L 219076 532 24;L 219078 538 104;L 219077 535 270];
 [L 219098 531 628;L 219100 531 662;L 219102 531 696;L 219104 531 730;L 219106 531 764;L 219108 531 798;L 219110 531 832;L 219112 532 25;L 219115 538 105;L 219114 535 272];
 [L 219135 531 629;L 219137 531 663;L 219139 531 697;L 219141 531 731;L 219143 531 765;L 219145 531 799;L 219147 531 833;L 219150 532 26;L 219152 538 106;L 219151 535 274];
 [L 219177 531 630;L 219179 531 664;L 219182 531 698;L 219184 531 732;L 219186 531 766;L 219189 531 800;L 219191 531 834;L 219193 532 27;L 219196 538 107;L 219195 535 276];
 [L 219220 531 631;L 219222 531 665;L 219224 531 699;L 219227 531 733;L 219229 531 767;L 219231 531 801;L 219234 531 835;L 219236 532 28;L 219238 538 108;L 219237 535 278];
 [L 219262 531 632;L 219265 531 666;L 219267 531 700;L 219269 531 734;L 219272 531 768;L 219274 531 802;L 219276 531 836;L 219278 532 29;L 219281 538 109;L 219280 535 280];
 [L 219305 531 633;L 219307 531 667;L 219310 531 701;L 219312 531 735;L 219314 531 769;L 219316 531 803;L 219319 531 837;L 219321 532 30;L 219324 538 110;L 219323 535 282];
 [L 219347 531 634;L 219349 531 668;L 219351 531 702;L 219353 531 736;L 219356 531 770;L 219358 531 804;L 219360 531 838;L 219363 532 31;L 219365 538 111;L 219364 535 284];
 [L 219390 531 635;L 219392 531 669;L 219395 531 703;L 219397 531 737;L 219399 531 771;L 219402 531 805;L 219404 531 839;L 219406 532 32;L 219409 538 112;L 219408 535 286];
 [L 219434 531 636;L 219436 531 670;L 219438 531 704;L 219441 531 738;L 219443 531 772;L 219445 531 806;L 219448 531 840;L 219450 532 33;L 219452 538 113;L 219451 535 288];
 [L 219476 531 637;L 219479 531 671;L 219481 531 705;L 219483 531 739;L 219486 531 773;L 219488 531 807;L 219490 531 841;L 219492 532 34;L 219495 538 114;L 219494 535 290];
 [L 219519 531 638;L 219521 531 672;L 219524 531 706;L 219526 531 740;L 219528 531 774;L 219530 531 808;L 219533 532 0;L 219535 532 35;L 219537 538 115;L 219536 535 292];
 [L 219561 531 639;L 219563 531 673;L 219565 531 707;L 219567 531 741;L 219570 531 775;L 219572 531 809;L 219574 532 1;L 219577 532 36;L 219579 538 116;L 219578 535 294];
 [L 219603 531 640;L 219605 531 674;L 219608 531 708;L 219610 531 742;L 219612 531 776;L 219615 531 810;L 219617 532 2;L 219619 532 37;L 219622 538 117;L 219621 535 296];
 [L 219647 531 641;L 219649 531 675;L 219651 531 709;L 219654 531 743;L 219656 531 777;L 219658 531 811;L 219661 532 3;L 219663 532 38;L 219665 538 118;L 219664 535 298];
 [L 219689 531 642;L 219693 531 676;L 219695 531 710;L 219697 531 744;L 219700 531 778;L 219702 531 812;L 219704 532 4;L 219706 532 39;L 219709 538 119;L 219708 535 300];
 [L 219733 531 643;L 219735 531 677;L 219737 531 711;L 219739 531 745;L 219741 531 779;L 219743 531 813;L 219746 532 5;L 219748 532 40;L 219751 538 120;L 219750 535 302]].
Definition pin q i:=nth i (nth q rows []) StateNextGrant.none.
Definition field q i:=Field 1 (MoveSample.pin (pin q i) 1).
Definition pair q i:=Cat (field q i) (field q (S i)).
Definition bundle q:=Cat (Cat (pair q O) (pair q 2)) (Cat (pair q 4) (pair q 6)).
Definition inv q:=VExprUniOp VUniNeg (RV.resize 8 (expr (bundle q))).
Definition incr q:=VExprBinOp VBinAdd (op (pin q 9)) (RV.lit 8 1).
Definition mask q:=VExprBinOp VBinBAnd (expr (bundle q)) (op (pin q 8)).
Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition test f q:=
 ResultCheck.drives_b f (cvt (pin q 9)) 8 (inv q) &&
 ResultCheck.drives_b f (cvt (pin q 8)) 8 (incr q) &&
 ResultCheck.drives_b f (cvt (ctl q)) 8 (mask q).
Definition ps:=map (fun i=>existsb (Nat.eqb i) [535;538;539]%nat) (seq 0 540).
Lemma cert:(let f:=ResultCheck.cache ps in forallb (test f) (seq 0 32))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma valid:(let rs:=MatchExtract.pages [531;532]%nat in forallb (fun q=>MatchExtract.ok rs (bundle q)) (seq 0 32))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring q:(q<32)%nat -> well (bundle q) /\
 drives (pin q 9) 8 (inv q) /\ drives (pin q 8) 8 (incr q) /\ drives (ctl q) 8 (mask q).
Proof.
 intro Q. split.
 - apply (MatchExtract.checked [531;532]%nat). pose proof valid as V. cbv zeta in V.
   apply forallb_forall with (x:=q) in V;[exact V|apply in_seq;lia].
 - pose proof cert as C. cbv zeta in C. apply forallb_forall with (x:=q) in C;[|apply in_seq;lia].
   unfold test in C. rewrite !andb_true_iff in C. destruct C as [[A B] D].
   repeat split;[rename A into E|rename B into E|rename D into E];
    exact (ResultCheck.drives_ok _ _ _ _ E).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector q:(q<32)%nat ->
 exists z,0<=z<256 /\ word st (id (ctl q))=firstbit z.
Proof.
 intro Q0. destruct (wiring _ Q0) as (W&Inv&Inc&D).
 pose proof (MatchTree.evaluate _ _ _ H W) as G.
 set (z:=contents st (bundle q)).
 change (good d st 8 (expr (bundle q)) z) in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 unfold inv in Inv. unfold incr in Inc. unfold mask in D.
  assert (I : ev d st (op (pin q 9)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (pin q 8)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  exists z. split;[exact B|]. apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
  split;[apply Z.mod_pos_bound;lia|exact A].
Qed.
Definition selected q i:=pick st 1 (SpecSavePins.gate q i)=?1.
Lemma unique q i j:(q<32)%nat -> (i<8)%nat -> (j<8)%nat -> selected q i=true -> selected q j=true -> i=j.
Proof.
 intros Q I J. destruct (vector q Q) as (z&B&E).
 assert (F:forall k,selected q k=true -> Z.testbit (firstbit z) (Z.of_nat k)=true).
 { intros k Y. rewrite <-E. apply Z.eqb_eq in Y.
   change (bitSlice (word st (id (ctl q))) (Z.of_nat k) (Z.of_nat k+1)=1) in Y.
   rewrite bitSlice_alt in Y by lia. unfold bitSlice' in Y. replace (Z.of_nat k+1-Z.of_nat k) with 1 in Y by lia.
   apply Z.testbit_true;[lia|exact Y]. }
 intros U V. pose proof (StateNextExclusive.first_slot _ _ B I (F _ U)) as X.
 pose proof (StateNextExclusive.first_slot _ _ B J (F _ V)) as Y.
 rewrite X in Y. apply Z.pow_inj_r in Y;lia.
Qed.
End Circuit.
End CsrPathFreeChoice.
