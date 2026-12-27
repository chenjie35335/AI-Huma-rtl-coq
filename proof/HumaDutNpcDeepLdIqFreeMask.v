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
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert HumaDutStqFastTypeScEncoder HumaDutGprPermitPins.
From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdIqFreeMask.
Definition pages:=[131;133;156;157;160;161;162;167;190;191;193;196;197;198;217;221;246;247;250;251;266;267;268;269;270;277;278;279;286;287;288;295;296;298;302;306;309;318;323;325;330;335;339;343;346;348;352;355;356;357;358;359;360;365;378;380;381;383;384;387;389;391;393;399;403;406;413;415;417;419;424;427;431;433;436;440;444;447;451;453;455;456;458;463;465;468;471;473;475;478;481;483;484;486;491;500;501;502;503;504;506;508;511;513;517;518;521;523;524;525;526;531;534;537;539;540;543;564;567;570;573;574;577;579;584;586]%nat.
Definition memo:=map (fun n=>existsb (Z.eqb (Z.of_nat n)) (map Z.of_nat pages)) (seq 0 860).
Import StqFastTypeScMask StqFastTypeScCert.
Definition selection i:=nth i [(L 157648 124 280);(L 157727 190 112);(L 157808 250 416);(L 157889 279 569);(L 157968 318 436);(L 158050 355 561);(L 158131 381 638);(L 158213 413 48)] (L 0 0 0).
Definition encoder i:=nth i [(L 157716 384 1214);(L 157796 417 194);(L 157877 451 197);(L 157957 473 317);(L 158038 501 868);(L 158121 518 1014);(L 158201 540 450);(L 158283 586 116)] (L 0 0 0).
Definition bottom i:=nth i [(L 157650 129 807);(L 157729 191 89);(L 157809 251 362);(L 157890 286 96);(L 157970 323 282);(L 158051 356 382);(L 158132 383 806);(L 158215 415 867)] (L 0 0 0).
Definition chains:=[[(L 157651 131 62);(L 157652 133 545);(L 157653 156 299);(L 157654 157 285);(L 157655 160 391);(L 157656 161 443);(L 157657 162 374);(L 157658 167 97);(L 157659 190 111);(L 157660 191 88);(L 157661 193 309);(L 157662 196 27);(L 157663 197 66);(L 157664 198 165);(L 157665 217 169);(L 157666 221 689);(L 157668 246 123);(L 157669 247 388);(L 157670 250 414);(L 157671 251 360);(L 157672 266 195);(L 157673 267 736);(L 157674 268 159);(L 157675 268 533);(L 157676 269 650);(L 157677 270 483);(L 157679 277 148);(L 157680 278 710);(L 157681 279 566);(L 157682 286 93);(L 157683 287 153);(L 157684 288 253);(L 157685 295 259);(L 157686 296 578);(L 157687 298 1110);(L 157688 302 886);(L 157690 306 557);(L 157691 309 327);(L 157692 318 432);(L 157693 323 278);(L 157694 325 543);(L 157695 330 107);(L 157696 335 177);(L 157697 339 659);(L 157698 343 495);(L 157699 346 539);(L 157701 348 599);(L 157702 352 417);(L 157703 355 556);(L 157704 356 377);(L 157705 357 389);(L 157706 358 379);(L 157707 359 141);(L 157708 360 140);(L 157709 360 572);(L 157710 365 180);(L 157712 378 80);(L 157713 380 257);(L 157714 381 632);(L 157715 383 800);(L 157716 384 1214)];
[(L 157730 193 310);(L 157731 196 28);(L 157732 197 67);(L 157733 198 166);(L 157734 217 170);(L 157735 221 690);(L 157736 246 124);(L 157737 247 389);(L 157739 250 415);(L 157740 251 361);(L 157741 266 196);(L 157742 267 737);(L 157743 268 160);(L 157744 268 534);(L 157745 269 651);(L 157746 270 484);(L 157747 277 149);(L 157748 278 711);(L 157750 279 567);(L 157751 286 94);(L 157752 287 154);(L 157753 288 254);(L 157754 295 260);(L 157755 296 579);(L 157756 298 1111);(L 157757 302 887);(L 157758 306 558);(L 157759 309 328);(L 157761 318 433);(L 157762 323 279);(L 157763 325 544);(L 157764 330 108);(L 157765 335 178);(L 157766 339 660);(L 157767 343 496);(L 157768 346 540);(L 157769 348 600);(L 157770 352 418);(L 157772 355 557);(L 157773 356 378);(L 157774 357 390);(L 157775 358 380);(L 157776 359 142);(L 157777 360 141);(L 157778 360 573);(L 157779 365 181);(L 157780 378 81);(L 157781 380 258);(L 157783 381 633);(L 157784 383 801);(L 157785 384 1215);(L 157786 387 239);(L 157787 389 122);(L 157788 391 717);(L 157789 393 136);(L 157790 399 231);(L 157791 403 370);(L 157792 406 660);(L 157794 413 42);(L 157795 415 861);(L 157796 417 194)];
[(L 157810 266 197);(L 157812 267 738);(L 157813 268 161);(L 157814 268 535);(L 157815 269 652);(L 157816 270 485);(L 157817 277 150);(L 157818 278 712);(L 157819 279 568);(L 157820 286 95);(L 157821 287 155);(L 157823 288 255);(L 157824 295 261);(L 157825 296 580);(L 157826 298 1112);(L 157827 302 888);(L 157828 306 559);(L 157829 309 329);(L 157830 318 434);(L 157831 323 280);(L 157832 325 545);(L 157834 330 109);(L 157835 335 179);(L 157836 339 661);(L 157837 343 497);(L 157838 346 541);(L 157839 348 601);(L 157840 352 419);(L 157841 355 558);(L 157842 356 379);(L 157843 357 391);(L 157845 358 381);(L 157846 359 143);(L 157847 360 142);(L 157848 360 574);(L 157849 365 182);(L 157850 378 82);(L 157851 380 259);(L 157852 381 634);(L 157853 383 802);(L 157854 384 1216);(L 157857 387 240);(L 157858 389 123);(L 157859 391 718);(L 157860 393 137);(L 157861 399 232);(L 157862 403 371);(L 157863 406 661);(L 157864 413 43);(L 157865 415 862);(L 157866 417 195);(L 157868 419 85);(L 157869 424 10);(L 157870 427 711);(L 157871 431 491);(L 157872 433 655);(L 157873 436 943);(L 157874 440 581);(L 157875 444 7);(L 157876 447 407);(L 157877 451 197)];
[(L 157891 287 156);(L 157892 288 256);(L 157893 295 262);(L 157895 296 581);(L 157896 298 1113);(L 157897 302 889);(L 157898 306 560);(L 157899 309 330);(L 157900 318 435);(L 157901 323 281);(L 157902 325 546);(L 157903 330 110);(L 157904 335 180);(L 157906 339 662);(L 157907 343 498);(L 157908 346 542);(L 157909 348 602);(L 157910 352 420);(L 157911 355 559);(L 157912 356 380);(L 157913 357 392);(L 157914 358 382);(L 157915 359 144);(L 157917 360 143);(L 157918 360 575);(L 157919 365 183);(L 157920 378 83);(L 157921 380 260);(L 157922 381 635);(L 157923 383 803);(L 157924 384 1217);(L 157925 387 241);(L 157926 389 124);(L 157928 391 719);(L 157929 393 138);(L 157930 399 233);(L 157931 403 372);(L 157932 406 662);(L 157933 413 44);(L 157934 415 863);(L 157935 417 196);(L 157936 419 86);(L 157937 424 11);(L 157939 427 712);(L 157940 431 492);(L 157941 433 656);(L 157942 436 944);(L 157943 440 582);(L 157944 444 8);(L 157945 447 408);(L 157946 451 198);(L 157947 451 923);(L 157948 453 3);(L 157950 455 266);(L 157951 456 868);(L 157952 458 370);(L 157953 463 222);(L 157954 465 218);(L 157955 468 6);(L 157956 471 60);(L 157957 473 317)];
[(L 157971 325 547);(L 157972 330 111);(L 157973 335 181);(L 157974 339 663);(L 157975 343 499);(L 157976 346 543);(L 157977 348 603);(L 157978 352 421);(L 157979 355 560);(L 157980 356 381);(L 157981 357 393);(L 157982 358 383);(L 157983 359 145);(L 157984 360 144);(L 157985 360 576);(L 157986 365 184);(L 157988 378 84);(L 157989 380 261);(L 157990 381 636);(L 157991 383 804);(L 157992 384 1218);(L 157994 387 242);(L 157995 389 125);(L 157996 391 720);(L 157997 393 139);(L 157998 399 234);(L 158000 403 373);(L 158001 406 663);(L 158002 413 45);(L 158003 415 864);(L 158004 417 197);(L 158005 419 87);(L 158006 424 12);(L 158007 427 713);(L 158008 431 493);(L 158009 433 657);(L 158012 436 945);(L 158013 440 583);(L 158014 444 9);(L 158015 447 409);(L 158016 451 199);(L 158017 451 924);(L 158018 453 4);(L 158019 455 267);(L 158020 456 869);(L 158021 458 371);(L 158023 463 223);(L 158024 465 219);(L 158025 468 7);(L 158026 471 61);(L 158027 473 318);(L 158029 475 286);(L 158030 478 200);(L 158031 481 925);(L 158032 483 67);(L 158033 484 140);(L 158034 486 296);(L 158035 491 369);(L 158036 500 221);(L 158037 501 320);(L 158038 501 868)];
[(L 158052 357 394);(L 158053 358 384);(L 158054 359 146);(L 158055 360 145);(L 158056 360 577);(L 158057 365 185);(L 158058 378 85);(L 158059 380 262);(L 158061 381 637);(L 158062 383 805);(L 158063 384 1219);(L 158064 387 243);(L 158065 389 126);(L 158066 391 721);(L 158067 393 140);(L 158068 399 235);(L 158069 403 374);(L 158070 406 664);(L 158071 413 46);(L 158072 415 865);(L 158073 417 198);(L 158074 419 88);(L 158075 424 13);(L 158077 427 714);(L 158078 431 494);(L 158079 433 658);(L 158080 436 946);(L 158081 440 584);(L 158083 444 10);(L 158084 447 410);(L 158085 451 200);(L 158086 451 925);(L 158087 453 5);(L 158089 455 268);(L 158090 456 870);(L 158091 458 372);(L 158092 463 224);(L 158093 465 220);(L 158095 468 8);(L 158096 471 62);(L 158097 473 319);(L 158098 475 287);(L 158099 478 201);(L 158101 481 926);(L 158102 483 68);(L 158103 484 141);(L 158104 486 297);(L 158105 491 370);(L 158107 500 222);(L 158108 501 321);(L 158109 501 869);(L 158110 502 645);(L 158111 503 605);(L 158113 504 352);(L 158114 504 719);(L 158115 506 53);(L 158116 508 677);(L 158117 511 37);(L 158119 513 120);(L 158120 517 147);(L 158121 518 1014)];
[(L 158133 384 1220);(L 158135 387 244);(L 158136 389 127);(L 158137 391 722);(L 158138 393 141);(L 158139 399 236);(L 158141 403 375);(L 158142 406 665);(L 158143 413 47);(L 158144 415 866);(L 158145 417 199);(L 158146 419 89);(L 158147 424 14);(L 158148 427 715);(L 158149 431 495);(L 158150 433 659);(L 158152 436 947);(L 158153 440 585);(L 158154 444 11);(L 158155 447 411);(L 158156 451 201);(L 158158 451 926);(L 158159 453 6);(L 158160 455 269);(L 158161 456 871);(L 158162 458 373);(L 158163 463 225);(L 158164 465 221);(L 158165 468 9);(L 158166 471 63);(L 158167 473 320);(L 158169 475 288);(L 158170 478 202);(L 158171 481 927);(L 158172 483 69);(L 158173 484 142);(L 158175 486 298);(L 158176 491 371);(L 158177 500 223);(L 158178 501 322);(L 158179 501 870);(L 158180 502 646);(L 158181 503 606);(L 158182 504 353);(L 158183 504 720);(L 158184 506 54);(L 158186 508 678);(L 158187 511 38);(L 158188 513 121);(L 158189 517 148);(L 158190 518 1015);(L 158192 521 127);(L 158193 523 0);(L 158194 524 235);(L 158195 525 153);(L 158196 526 950);(L 158197 531 489);(L 158198 534 27);(L 158199 537 15);(L 158200 539 257);(L 158201 540 450)];
[(L 158216 417 200);(L 158217 419 90);(L 158218 424 15);(L 158220 427 716);(L 158221 431 496);(L 158222 433 660);(L 158223 436 948);(L 158224 440 586);(L 158225 444 12);(L 158226 447 412);(L 158227 451 202);(L 158228 451 927);(L 158229 453 7);(L 158231 455 270);(L 158232 456 872);(L 158233 458 374);(L 158234 463 226);(L 158235 465 222);(L 158237 468 10);(L 158238 471 64);(L 158239 473 321);(L 158240 475 289);(L 158241 478 203);(L 158242 481 928);(L 158243 483 70);(L 158244 484 143);(L 158245 486 299);(L 158246 491 372);(L 158248 500 224);(L 158249 501 323);(L 158250 501 871);(L 158251 502 647);(L 158252 503 607);(L 158254 504 354);(L 158255 504 721);(L 158256 506 55);(L 158257 508 679);(L 158258 511 39);(L 158259 513 122);(L 158260 517 149);(L 158261 518 1016);(L 158262 521 128);(L 158263 523 1);(L 158264 524 236);(L 158265 525 154);(L 158266 526 951);(L 158267 531 490);(L 158268 534 28);(L 158270 537 16);(L 158271 539 258);(L 158272 540 451);(L 158273 543 769);(L 158274 564 680);(L 158275 567 970);(L 158276 570 53);(L 158277 573 38);(L 158278 574 1035);(L 158279 577 146);(L 158281 579 584);(L 158282 584 852);(L 158283 586 116)]].
Definition ports j:=combine (nth j chains []) (map snd StqFastTypeScCert.ports).
Lemma shape j : (j<8)%nat -> atwidth (selection j) 64.
Proof. intro J. do 8 (destruct j;[vm_compute;auto|]);lia. Qed.
Section Port.
Variable j:nat.
Hypothesis J:(j<8)%nat.
Local Notation selected := (selection j).
Fixpoint expr p i := match p with
 | Zero w=>RV.lit w 0 | Probe=>tap_expr 1 (t selected 64 i)
 | Join u v=>join (width u+width v) (width v) (expr u i) (expr v i) end.
Definition chosen st i := Z.testbit (word st (id selected)) i.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read i p : valid p -> 0<=i<64 ->
 good d st (width p) (expr p i) (num p (chosen st i)).
Proof.
 induction p as [n| |a A b B];cbn [valid width expr num];intros V I.
 - split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
 - pose proof (RobFlags.bit_at d st H (t selected 64 i)
      ltac:(split;[exact (shape _ J)|cbn [t offset size];lia])) as F.
   change (ev d st (tap_expr 1 (t selected 64 i))=value 1
     (Z.b2z (bitSlice (word st (id selected)) i (i+1)=?1))) in F.
   rewrite Reclaim.extract in F by lia. split;[destruct (chosen _ _);cbn;lia|exact F].
 - destruct V as (P & Q & R & S). exact (LoadAddress.combine _ _ _ _ _ _ _ _ R S (A P I) (B Q I)).
Qed.
Definition mask st i := if chosen st i then i else 0.
Lemma piece i p : certified i p -> 0<=i<64 ->
 good d st 6 (expr p i) (mask st i).
Proof.
 intros (V & W & X & Y) I. pose proof (read i p V I) as R. rewrite W in R.
 unfold mask. destruct (chosen st i);[now rewrite X in R|now rewrite Y in R].
Qed.
End Circuit.
Fixpoint ok i l ps :=
 match ps with
 | [] => i=64 /\ id l=id (encoder j)
 | (r,p)::ts=>i<64 /\ certified i p /\ drives r 6 (VExprBinOp VBinBOr (op l) (expr p i)) /\ ok (i+1) r ts
 end.
Fixpoint verify (f:ResultCheck.lookup_fn) i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?id (encoder j))
 | (r,p)::ts=>(i<?64) && legal p && (width p=?6) && (num p true=?i) && (num p false=?0) &&
    NpcBankCheck.drive f r 6 (VExprBinOp VBinBOr (op l) (expr p i)) && verify f (i+1) r ts
 end.
Lemma extract i l ps : verify (ResultCheck.cache memo) i l ps=true -> ok i l ps.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l;cbn [verify ok].
 - rewrite andb_true_iff,!Z.eqb_eq;auto.
 - rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq. intros [[[[[[A B] C] D] E] F] G].
   exact (conj A (conj (conj (sound _ B) (conj C (conj D E)))
    (conj (NpcBankCheck.drive_ok _ _ _ _ F) (IH _ _ G)))).
Qed.
End Port.
Lemma checked : let f:=ResultCheck.cache memo in
 forallb (fun j=>verify j f 3 (bottom j) (ports j)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert j : (j<8)%nat -> ok j 3 (bottom j) (ports j).
Proof. intro J. apply extract. exact (proj1 (forallb_forall _ _) checked j ltac:(apply in_seq;lia)). Qed.
End NpcDeepLdIqFreeMask.
