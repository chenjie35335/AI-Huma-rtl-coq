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
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutStqFastTypeQRank
 HumaDutStqFastTypeQSend HumaDutStqCommit HumaDutNpc HumaDutLdEnable HumaDutSqNextGeneration.
From Huma Require Import HumaDutStqFastTypeQOpEdge HumaDutStqFastTypeQOpLink.
From Huma Require Import HumaDutLdOwnerClass HumaDutRobDoneOffers.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore HumaDutMemReadyRing.


From Huma Require Import HumaDutStqArray.
From Huma Require Import HumaDutStqFastTypeQIdLayout HumaDutStqFastTypeQIdCert.
Module StqFastTypeQBLayout.
Import StqUpdate.
Definition pins:=[[(Pin 279158 527 104);(Pin 279151 492 49);(Pin 117808 416 372);(Pin 117935 525 186);(Pin 279150 109 791);(Pin 117941 23 751);(Pin 367158 2 285)];
[(Pin 279075 527 105);(Pin 279068 492 52);(Pin 117987 416 368);(Pin 118111 525 187);(Pin 279067 109 790);(Pin 118117 23 752);(Pin 367145 2 272)];
[(Pin 278848 527 106);(Pin 278841 492 55);(Pin 118166 416 364);(Pin 118293 525 188);(Pin 278840 109 789);(Pin 118299 23 753);(Pin 367044 2 171)];
[(Pin 278775 527 107);(Pin 278768 492 58);(Pin 118342 416 360);(Pin 118470 525 189);(Pin 278767 109 788);(Pin 118475 23 754);(Pin 367036 2 163)];
[(Pin 278707 527 108);(Pin 278700 492 61);(Pin 118523 416 356);(Pin 118646 525 190);(Pin 278699 109 787);(Pin 118652 23 755);(Pin 367027 2 154)];
[(Pin 278593 527 109);(Pin 278586 492 64);(Pin 118699 416 352);(Pin 118829 525 191);(Pin 278585 109 786);(Pin 118835 23 756);(Pin 367005 2 132)];
[(Pin 277787 527 110);(Pin 277780 492 67);(Pin 118879 416 348);(Pin 119005 525 192);(Pin 277778 109 785);(Pin 119011 23 757);(Pin 366656 1 2052)];
[(Pin 277704 527 111);(Pin 277698 492 70);(Pin 119060 416 344);(Pin 119184 525 193);(Pin 277696 109 784);(Pin 119190 23 758);(Pin 366644 1 2040)];
[(Pin 277621 527 112);(Pin 277614 492 73);(Pin 119236 416 340);(Pin 119363 525 194);(Pin 277613 109 783);(Pin 119370 23 759);(Pin 366632 1 2028)];
[(Pin 277542 527 113);(Pin 277535 492 76);(Pin 119416 416 336);(Pin 119542 525 195);(Pin 277534 109 782);(Pin 119548 23 760);(Pin 366619 1 2015)];
[(Pin 277441 527 114);(Pin 277434 492 79);(Pin 119596 416 332);(Pin 119722 525 196);(Pin 277433 109 781);(Pin 119728 23 761);(Pin 366598 1 1994)];
[(Pin 277356 527 115);(Pin 277349 492 82);(Pin 119773 416 328);(Pin 119899 525 197);(Pin 277348 109 780);(Pin 119904 23 762);(Pin 366580 1 1976)];
[(Pin 277266 527 116);(Pin 277260 492 85);(Pin 119953 416 324);(Pin 120081 525 198);(Pin 277259 109 779);(Pin 120087 23 763);(Pin 366560 1 1956)];
[(Pin 277184 527 117);(Pin 277178 492 88);(Pin 120131 416 320);(Pin 120259 525 199);(Pin 277177 109 778);(Pin 120265 23 764);(Pin 366544 1 1940)];
[(Pin 277106 527 118);(Pin 277100 492 91);(Pin 120312 416 316);(Pin 120436 525 200);(Pin 277099 109 777);(Pin 120442 23 765);(Pin 366530 1 1926)];
[(Pin 277033 527 119);(Pin 277027 492 94);(Pin 120490 416 312);(Pin 120616 525 201);(Pin 277026 109 776);(Pin 120622 23 766);(Pin 366520 1 1916)];
[(Pin 276927 527 120);(Pin 276920 492 97);(Pin 120665 416 308);(Pin 120792 525 202);(Pin 276919 109 775);(Pin 120797 23 767);(Pin 366494 1 1890)];
[(Pin 276855 527 121);(Pin 276849 492 100);(Pin 120846 416 304);(Pin 120971 525 203);(Pin 276848 109 774);(Pin 120977 23 768);(Pin 366485 1 1881)];
[(Pin 276776 527 122);(Pin 276769 492 103);(Pin 121024 416 300);(Pin 121152 525 204);(Pin 276768 109 773);(Pin 121157 23 769);(Pin 366472 1 1868)];
[(Pin 276700 527 123);(Pin 276693 492 106);(Pin 121202 416 296);(Pin 121328 525 205);(Pin 276692 109 772);(Pin 121334 23 770);(Pin 366462 1 1858)];
[(Pin 276609 527 124);(Pin 276602 492 109);(Pin 121383 416 292);(Pin 121508 525 206);(Pin 276601 109 771);(Pin 121514 23 771);(Pin 366442 1 1838)];
[(Pin 276418 527 125);(Pin 276412 492 112);(Pin 121559 416 288);(Pin 121685 525 207);(Pin 276411 109 770);(Pin 121692 23 772);(Pin 366421 1 1817)];
[(Pin 276248 527 126);(Pin 276242 492 115);(Pin 121739 416 284);(Pin 121865 525 208);(Pin 276241 109 769);(Pin 121871 23 773);(Pin 366402 1 1798)];
[(Pin 276112 527 127);(Pin 276106 492 118);(Pin 121917 416 280);(Pin 122044 525 209);(Pin 276105 109 768);(Pin 122050 23 774);(Pin 366386 1 1782)];
[(Pin 276044 527 128);(Pin 276038 492 121);(Pin 122096 416 276);(Pin 122221 525 210);(Pin 276037 109 767);(Pin 122227 23 775);(Pin 366375 1 1771)];
[(Pin 275976 527 129);(Pin 275970 492 124);(Pin 122275 416 272);(Pin 122402 525 211);(Pin 275969 109 766);(Pin 122408 23 776);(Pin 366365 1 1761)];
[(Pin 275909 527 130);(Pin 275903 492 127);(Pin 122452 416 268);(Pin 122580 525 212);(Pin 275902 109 765);(Pin 122585 23 777);(Pin 366355 1 1751)];
[(Pin 275837 527 131);(Pin 275831 492 130);(Pin 122632 416 264);(Pin 122755 525 213);(Pin 275829 109 764);(Pin 122761 23 778);(Pin 366341 1 1737)];
[(Pin 275764 527 132);(Pin 275757 492 133);(Pin 122809 416 260);(Pin 122937 525 214);(Pin 275756 109 763);(Pin 122944 23 779);(Pin 366325 1 1721)];
[(Pin 275691 527 133);(Pin 275683 492 136);(Pin 122987 416 256);(Pin 123113 525 215);(Pin 275682 109 762);(Pin 123119 23 780);(Pin 366310 1 1706)];
[(Pin 275616 527 134);(Pin 275610 492 139);(Pin 123169 416 252);(Pin 123293 525 216);(Pin 275609 109 761);(Pin 123299 23 781);(Pin 366296 1 1692)];
[(Pin 275541 527 135);(Pin 275534 492 142);(Pin 123344 416 248);(Pin 123472 525 217);(Pin 275533 109 760);(Pin 123477 23 782);(Pin 366278 1 1674)];
[(Pin 275465 527 136);(Pin 275459 492 145);(Pin 123524 416 244);(Pin 123650 525 218);(Pin 275458 109 759);(Pin 123656 23 783);(Pin 366262 1 1658)];
[(Pin 275392 527 137);(Pin 275385 492 148);(Pin 123703 416 240);(Pin 123829 525 219);(Pin 275384 109 758);(Pin 123835 23 784);(Pin 366247 1 1643)];
[(Pin 275315 527 138);(Pin 275308 492 151);(Pin 123881 416 236);(Pin 124007 525 220);(Pin 275307 109 757);(Pin 124012 23 785);(Pin 366228 1 1624)];
[(Pin 275245 527 139);(Pin 275239 492 154);(Pin 124060 416 232);(Pin 124186 525 221);(Pin 275238 109 756);(Pin 124192 23 786);(Pin 366217 1 1613)];
[(Pin 275169 527 140);(Pin 275162 492 157);(Pin 124238 416 228);(Pin 124366 525 222);(Pin 275161 109 755);(Pin 124372 23 787);(Pin 366198 1 1594)];
[(Pin 275092 527 141);(Pin 275085 492 160);(Pin 124417 416 224);(Pin 124542 525 223);(Pin 275083 109 754);(Pin 124548 23 788);(Pin 366179 1 1575)];
[(Pin 275020 527 142);(Pin 275013 492 163);(Pin 124597 416 220);(Pin 124723 525 224);(Pin 275012 109 753);(Pin 124729 23 789);(Pin 366167 1 1563)];
[(Pin 274944 527 143);(Pin 274938 492 166);(Pin 124771 416 216);(Pin 124898 525 225);(Pin 274937 109 752);(Pin 124904 23 790);(Pin 366155 1 1551)];
[(Pin 274870 527 144);(Pin 274863 492 169);(Pin 124953 416 212);(Pin 125076 525 226);(Pin 274862 109 751);(Pin 125081 23 791);(Pin 366141 1 1537)];
[(Pin 274795 527 145);(Pin 274788 492 172);(Pin 125127 416 208);(Pin 125256 525 227);(Pin 274787 109 750);(Pin 125263 23 792);(Pin 366127 1 1523)];
[(Pin 274721 527 146);(Pin 274714 492 175);(Pin 125313 416 204);(Pin 125442 525 228);(Pin 274713 109 749);(Pin 125448 23 793);(Pin 366112 1 1508)];
[(Pin 274649 527 147);(Pin 274643 492 178);(Pin 125495 416 200);(Pin 125622 525 229);(Pin 274642 109 748);(Pin 125628 23 794);(Pin 366099 1 1495)];
[(Pin 274576 527 148);(Pin 274570 492 181);(Pin 125674 416 196);(Pin 125798 525 230);(Pin 274569 109 747);(Pin 125804 23 795);(Pin 366084 1 1480)];
[(Pin 274502 527 149);(Pin 274496 492 184);(Pin 125851 416 192);(Pin 125978 525 231);(Pin 274495 109 746);(Pin 125983 23 796);(Pin 366068 1 1464)];
[(Pin 274429 527 150);(Pin 274423 492 187);(Pin 126026 416 188);(Pin 126154 525 232);(Pin 274422 109 745);(Pin 126160 23 797);(Pin 366055 1 1451)];
[(Pin 274358 527 151);(Pin 274351 492 190);(Pin 126207 416 184);(Pin 126329 525 233);(Pin 274349 109 744);(Pin 126335 23 798);(Pin 366043 1 1439)];
[(Pin 274284 527 152);(Pin 274277 492 193);(Pin 126384 416 180);(Pin 126510 525 234);(Pin 274276 109 743);(Pin 126517 23 799);(Pin 366031 1 1427)];
[(Pin 274210 527 153);(Pin 274203 492 196);(Pin 126561 416 176);(Pin 126686 525 235);(Pin 274202 109 742);(Pin 126692 23 800);(Pin 366019 1 1415)];
[(Pin 274136 527 154);(Pin 274129 492 199);(Pin 126738 416 172);(Pin 126862 525 236);(Pin 274128 109 741);(Pin 126868 23 801);(Pin 366007 1 1403)];
[(Pin 274061 527 155);(Pin 274055 492 202);(Pin 126912 416 168);(Pin 127039 525 237);(Pin 274054 109 740);(Pin 127045 23 802);(Pin 365996 1 1392)];
[(Pin 273981 527 156);(Pin 273974 492 205);(Pin 127094 416 164);(Pin 127216 525 238);(Pin 273973 109 739);(Pin 127222 23 803);(Pin 365984 1 1380)];
[(Pin 273905 527 157);(Pin 273898 492 208);(Pin 127269 416 160);(Pin 127398 525 239);(Pin 273897 109 738);(Pin 127404 23 804);(Pin 365968 1 1364)];
[(Pin 273829 527 158);(Pin 273822 492 211);(Pin 127444 416 156);(Pin 127574 525 240);(Pin 273821 109 737);(Pin 127579 23 805);(Pin 365951 1 1347)];
[(Pin 273752 527 159);(Pin 273745 492 214);(Pin 127626 416 152);(Pin 127749 525 241);(Pin 273743 109 736);(Pin 127754 23 806);(Pin 365935 1 1331)];
[(Pin 273676 527 160);(Pin 273669 492 217);(Pin 127792 416 148);(Pin 127906 525 242);(Pin 273668 109 735);(Pin 127911 23 807);(Pin 365920 1 1316)];
[(Pin 273586 527 161);(Pin 273579 492 220);(Pin 127948 416 144);(Pin 128062 525 243);(Pin 273578 109 734);(Pin 128067 23 808);(Pin 365909 1 1305)];
[(Pin 273506 527 162);(Pin 273500 492 223);(Pin 128105 416 140);(Pin 128218 525 244);(Pin 273499 109 733);(Pin 128223 23 809);(Pin 365895 1 1291)];
[(Pin 360231 527 163);(Pin 360225 492 226);(Pin 128261 416 136);(Pin 128375 525 245);(Pin 360224 109 796);(Pin 128380 23 810);(Pin 395018 14 845)];
[(Pin 360159 527 164);(Pin 360153 492 229);(Pin 128417 416 388);(Pin 128532 525 246);(Pin 360152 109 795);(Pin 128537 23 811);(Pin 395003 14 830)];
[(Pin 360087 527 165);(Pin 360080 492 232);(Pin 128579 416 384);(Pin 128693 525 247);(Pin 360079 109 794);(Pin 128698 23 812);(Pin 394989 14 816)];
[(Pin 360012 527 166);(Pin 360006 492 235);(Pin 128740 416 380);(Pin 128864 525 248);(Pin 360005 109 793);(Pin 128869 23 813);(Pin 394974 14 801)];
[(Pin 359924 527 167);(Pin 359917 492 238);(Pin 128915 416 376);(Pin 129042 525 249);(Pin 359916 109 792);(Pin 129047 23 814);(Pin 394962 14 789)]].
Definition atq q n:=nth n (nth (Z.to_nat q) pins []) (Pin 0 0 0).
Definition payload q:=fresh (port_at q).
Definition a q:=alloc (port_at q).
Definition z q:=atq q 0.
Definition g q:=atq q 1.
Definition b q:=atq q 2.
Definition c q:=atq q 3.
Definition y q:=atq q 4.
Definition m q:=atq q 5.
Definition u q:=atq q 6.
Definition live q:=Tap 117591 128 (Some q) 105 66.
Definition next q:=VExprCond (ref (a q)) (join 37 5 (slice (payload q) 44 3 32) (RV.lit 5 0))
 (join 37 5 (ref (g q)) (join 5 3 (ref (b q)) (ref (c q)))).
Definition layout (f:WbRobMask.lookup_fn) q:=
 let r:=old q 0 in
 id r=StqArray.base q /\ member f r 32 /\ member f (b q) 2 /\ member f (c q) 3 /\
 input_at (id (u q)) (pg (u q)) (ix (u q)) /\
 route_eq f (m q) 32 (VExprBinOp VBinBAnd (ref r) (node 157134)) /\
 route_eq f (y q) 32 (VExprCond (tap_expr 1 (live q)) (ref (m q)) (ref r)) /\
 route_eq f (g q) 32 (VExprCond (ref (a q)) (ref (u q)) (ref (y q))) /\
 route_eq f (z q) 37 (next q) /\
 f (pg r) (ix r)=Some (RV.Eqn (id r) 32 true None (RV.resize 32 (slice (z q) 37 5 32))).
Local Opaque pins all.
Definition shape (f:WbRobMask.lookup_fn) p w :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u _ None _) => (j =? id p) && (u =? w)
 | _=>false end.
Lemma shape_ok f p w : shape f p w=true -> member f p w.
Proof.
 unfold shape,member. destruct (f _ _) as [[j t z0 [k|] e]|];try discriminate.
 now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Definition routed_b (f:WbRobMask.lookup_fn) p w t e :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u v None x) => (j =? id p) && (u =? w) && Bool.eqb v t &&
    StqFastTypeQIdCert.same x (RV.resize w e)
 | _=>false end.
Lemma routed_ok f p w t e : routed_b f p w t e=true ->
 f (pg p) (ix p)=Some (RV.Eqn (id p) w t None (RV.resize w e)).
Proof.
 unfold routed_b. destruct (f _ _) as [[j l tt [k|] x]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,Bool.eqb_true_iff. intros [[[-> ->] ->] X].
 now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Definition is_input p :=
 match row_at inputs (pg p) (ix p) with
 | Some (RV.Eqn j _ _ None _) => j =? id p | _=>false end.
Lemma is_input_ok p : is_input p=true -> input_at (id p) (pg p) (ix p).
Proof. unfold is_input,input_at. destruct (row_at inputs _ _) as [[j l h [k|] x]|];try discriminate. apply Z.eqb_eq. Qed.
Definition test f n :=
 let q:=Z.of_nat n in let r:=old q 0 in
 (id r=?StqArray.base q) && shape f r 32 && shape f (b q) 2 && shape f (c q) 3 &&
 is_input (u q) &&
 routed_b f (m q) 32 false (VExprBinOp VBinBAnd (ref r) (node 157134)) &&
 routed_b f (y q) 32 false (VExprCond (tap_expr 1 (live q)) (ref (m q)) (ref r)) &&
 routed_b f (g q) 32 false (VExprCond (ref (a q)) (ref (u q)) (ref (y q))) &&
 routed_b f (z q) 37 false (next q) &&
 routed_b f r 32 true (slice (z q) 37 5 32).
Lemma reflect_layout f n : test f n=true -> layout f (Z.of_nat n).
Proof.
 unfold test. rewrite !andb_true_iff,Z.eqb_eq. intros [[[[[[[[[J R] B] C] I] M] Y] G] Z0] A].
 apply shape_ok in R,B,C. apply is_input_ok in I. apply routed_ok in M,Y,G,Z0,A.
 exact (conj J (conj R (conj B (conj C (conj I (conj M (conj Y (conj G (conj Z0 A))))))))).
Qed.
Local Notation memo:=(WbRobMask.cache [14;23;109;416;492;525;527;856;857]%nat).
Lemma checked : (let f:=memo in forallb (test f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check q : 0<=q<64 -> layout (row_at cells) q.
Proof.
 intro Q. pose proof checked as V. cbv zeta in V. pose proof (reflect_layout _ _ (proj1 (forallb_forall _ _) V (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia)))) as C.
 rewrite Z2Nat.id in C by lia. unfold layout,member,route_eq in C.
 repeat rewrite WbRobMask.cache_ok in C. exact C.
Qed.
End StqFastTypeQBLayout.
