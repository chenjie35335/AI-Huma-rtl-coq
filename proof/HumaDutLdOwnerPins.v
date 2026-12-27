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
Module LdOwnerPins.
Record row := Row { merged:pin; alloc:pin; payload:pin; tag:pin; epoch:pin }.
Definition rows := [
 Row (Pin 358429 768 486) (Pin 129655 745 192) (Pin 358782 767 792) (Pin 245632 855 781) (Pin 245631 855 780);
 Row (Pin 357985 768 489) (Pin 130077 745 193) (Pin 358339 767 793) (Pin 245907 855 1056) (Pin 245906 855 1055);
 Row (Pin 357577 768 492) (Pin 130487 745 194) (Pin 357902 767 794) (Pin 246182 855 1331) (Pin 246181 855 1330);
 Row (Pin 357146 768 495) (Pin 130902 745 195) (Pin 357486 767 795) (Pin 246457 855 1606) (Pin 246456 855 1605);
 Row (Pin 356726 768 498) (Pin 131307 745 196) (Pin 357061 767 796) (Pin 246732 856 222) (Pin 246731 856 221);
 Row (Pin 356276 768 501) (Pin 131692 745 197) (Pin 356643 767 797) (Pin 247007 856 497) (Pin 247006 856 496);
 Row (Pin 355829 768 504) (Pin 132127 745 198) (Pin 356186 767 798) (Pin 247132 856 622) (Pin 247131 856 621);
 Row (Pin 355379 768 507) (Pin 132517 745 199) (Pin 355737 767 799) (Pin 247157 856 647) (Pin 247156 856 646);
 Row (Pin 354923 768 510) (Pin 132879 745 200) (Pin 355286 767 800) (Pin 247182 856 672) (Pin 247181 856 671);
 Row (Pin 354474 768 513) (Pin 133275 745 201) (Pin 354831 767 801) (Pin 247207 856 697) (Pin 247206 856 696);
 Row (Pin 354046 768 516) (Pin 133665 745 202) (Pin 354382 767 802) (Pin 245657 855 806) (Pin 245656 855 805);
 Row (Pin 353622 768 519) (Pin 134082 745 203) (Pin 353967 767 803) (Pin 245682 855 831) (Pin 245681 855 830);
 Row (Pin 353209 768 522) (Pin 134518 745 204) (Pin 353528 767 804) (Pin 245707 855 856) (Pin 245706 855 855);
 Row (Pin 352777 768 525) (Pin 134931 745 205) (Pin 353124 767 805) (Pin 245732 855 881) (Pin 245731 855 880);
 Row (Pin 352369 768 528) (Pin 135326 745 206) (Pin 352692 767 806) (Pin 245757 855 906) (Pin 245756 855 905);
 Row (Pin 351913 768 531) (Pin 135722 745 207) (Pin 352274 767 807) (Pin 245782 855 931) (Pin 245781 855 930);
 Row (Pin 351464 768 534) (Pin 136118 745 208) (Pin 351823 767 808) (Pin 245807 855 956) (Pin 245806 855 955);
 Row (Pin 351020 768 537) (Pin 136518 745 209) (Pin 351373 767 809) (Pin 245832 855 981) (Pin 245831 855 980);
 Row (Pin 350555 768 540) (Pin 136954 745 210) (Pin 350928 767 810) (Pin 245857 855 1006) (Pin 245856 855 1005);
 Row (Pin 350111 768 543) (Pin 137384 745 211) (Pin 350468 767 811) (Pin 245882 855 1031) (Pin 245881 855 1030);
 Row (Pin 349661 768 546) (Pin 137778 745 212) (Pin 350019 767 812) (Pin 245932 855 1081) (Pin 245931 855 1080);
 Row (Pin 349225 768 549) (Pin 138164 745 213) (Pin 349577 767 813) (Pin 245957 855 1106) (Pin 245956 855 1105);
 Row (Pin 348815 768 552) (Pin 138565 745 214) (Pin 349140 767 814) (Pin 245982 855 1131) (Pin 245981 855 1130);
 Row (Pin 348399 768 555) (Pin 138953 745 215) (Pin 348727 767 815) (Pin 246007 855 1156) (Pin 246006 855 1155);
 Row (Pin 347999 768 558) (Pin 139389 745 216) (Pin 348320 767 816) (Pin 246032 855 1181) (Pin 246031 855 1180);
 Row (Pin 347556 768 561) (Pin 139823 745 217) (Pin 347915 767 817) (Pin 246057 855 1206) (Pin 246056 855 1205);
 Row (Pin 347100 768 564) (Pin 140229 745 218) (Pin 347460 767 818) (Pin 246082 855 1231) (Pin 246081 855 1230);
 Row (Pin 346655 768 567) (Pin 140609 745 219) (Pin 347011 767 819) (Pin 246107 855 1256) (Pin 246106 855 1255);
 Row (Pin 346195 768 570) (Pin 141007 745 220) (Pin 346568 767 820) (Pin 246132 855 1281) (Pin 246131 855 1280);
 Row (Pin 345747 768 573) (Pin 141394 745 221) (Pin 346103 767 821) (Pin 246157 855 1306) (Pin 246156 855 1305);
 Row (Pin 345287 768 576) (Pin 141831 745 222) (Pin 345655 767 822) (Pin 246207 855 1356) (Pin 246206 855 1355);
 Row (Pin 344858 768 579) (Pin 142267 745 223) (Pin 345207 767 823) (Pin 246232 855 1381) (Pin 246231 855 1380);
 Row (Pin 344442 768 582) (Pin 142664 745 224) (Pin 344763 767 824) (Pin 246257 855 1406) (Pin 246256 855 1405);
 Row (Pin 344008 768 585) (Pin 143051 745 225) (Pin 344355 767 825) (Pin 246282 855 1431) (Pin 246281 855 1430);
 Row (Pin 343609 768 588) (Pin 143450 745 226) (Pin 343928 767 826) (Pin 246307 855 1456) (Pin 246306 855 1455);
 Row (Pin 343166 768 591) (Pin 143833 745 227) (Pin 343519 767 827) (Pin 246332 855 1481) (Pin 246331 855 1480);
 Row (Pin 342734 768 594) (Pin 144266 745 228) (Pin 343074 767 828) (Pin 246357 855 1506) (Pin 246356 855 1505);
 Row (Pin 342304 768 597) (Pin 144702 745 229) (Pin 342647 767 829) (Pin 246382 855 1531) (Pin 246381 855 1530);
 Row (Pin 341851 768 600) (Pin 145108 745 230) (Pin 342212 767 830) (Pin 246407 855 1556) (Pin 246406 855 1555);
 Row (Pin 341403 768 603) (Pin 145496 745 231) (Pin 341760 767 831) (Pin 246432 855 1581) (Pin 246431 855 1580);
 Row (Pin 340612 768 606) (Pin 145892 745 232) (Pin 341317 767 832) (Pin 246482 855 1631) (Pin 246481 855 1630);
 Row (Pin 335263 768 609) (Pin 146279 745 233) (Pin 339654 767 833) (Pin 246507 855 1656) (Pin 246506 855 1655);
 Row (Pin 330789 768 612) (Pin 146701 745 234) (Pin 334516 767 834) (Pin 246532 856 22) (Pin 246531 856 21);
 Row (Pin 325082 768 615) (Pin 147138 745 235) (Pin 329824 767 835) (Pin 246557 856 47) (Pin 246556 856 46);
 Row (Pin 319553 768 618) (Pin 147545 745 236) (Pin 324223 767 836) (Pin 246582 856 72) (Pin 246581 856 71);
 Row (Pin 313884 768 621) (Pin 147939 745 237) (Pin 318634 767 837) (Pin 246607 856 97) (Pin 246606 856 96);
 Row (Pin 308147 768 624) (Pin 148339 745 238) (Pin 312962 767 838) (Pin 246632 856 122) (Pin 246631 856 121);
 Row (Pin 302705 768 627) (Pin 148730 745 239) (Pin 307283 767 839) (Pin 246657 856 147) (Pin 246656 856 146);
 Row (Pin 297301 768 630) (Pin 149136 745 240) (Pin 301836 767 840) (Pin 246682 856 172) (Pin 246681 856 171);
 Row (Pin 291969 768 633) (Pin 149574 745 241) (Pin 296434 767 841) (Pin 246707 856 197) (Pin 246706 856 196);
 Row (Pin 286522 768 636) (Pin 149998 745 242) (Pin 291109 767 842) (Pin 246757 856 247) (Pin 246756 856 246);
 Row (Pin 281722 768 639) (Pin 150390 745 243) (Pin 285649 767 843) (Pin 246782 856 272) (Pin 246781 856 271);
 Row (Pin 278904 768 642) (Pin 150780 745 244) (Pin 281071 767 844) (Pin 246807 856 297) (Pin 246806 856 296);
 Row (Pin 273628 768 645) (Pin 151180 745 245) (Pin 278218 767 845) (Pin 246832 856 322) (Pin 246831 856 321);
 Row (Pin 359364 768 648) (Pin 151572 745 246) (Pin 272862 767 846) (Pin 246857 856 347) (Pin 246856 856 346);
 Row (Pin 355052 768 651) (Pin 152006 745 247) (Pin 358714 767 847) (Pin 246882 856 372) (Pin 246881 856 371);
 Row (Pin 350627 768 654) (Pin 152445 745 248) (Pin 354294 767 848) (Pin 246907 856 397) (Pin 246906 856 396);
 Row (Pin 346202 768 657) (Pin 152846 745 249) (Pin 349905 767 849) (Pin 246932 856 422) (Pin 246931 856 421);
 Row (Pin 341784 768 660) (Pin 153240 745 250) (Pin 345507 767 850) (Pin 246957 856 447) (Pin 246956 856 446);
 Row (Pin 297423 768 663) (Pin 153635 745 251) (Pin 341124 767 851) (Pin 246982 856 472) (Pin 246981 856 471);
 Row (Pin 341913 768 666) (Pin 154039 745 252) (Pin 289022 767 852) (Pin 247032 856 522) (Pin 247031 856 521);
 Row (Pin 334968 768 669) (Pin 154442 745 253) (Pin 361519 767 853) (Pin 247057 856 547) (Pin 247056 856 546);
 Row (Pin 334514 768 672) (Pin 154851 745 254) (Pin 334882 767 854) (Pin 247082 856 572) (Pin 247081 856 571);
 Row (Pin 333600 768 675) (Pin 155264 745 255) (Pin 334424 767 855) (Pin 247107 856 597) (Pin 247106 856 596)].
Definition route q := nth (Z.to_nat q) rows (Row (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0) (Pin 0 0 0)).
Definition cache :=
 let b745 := StqPack.bank 745 in let b767 := StqPack.bank 767 in let b768 := StqPack.bank 768 in
 let b855 := StqPack.bank 855 in let b856 := StqPack.bank 856 in
 fun p n => nth_error (
 if Z.of_nat p =? 745 then b745 else if Z.of_nat p =? 767 then b767 else
 if Z.of_nat p =? 768 then b768 else if Z.of_nat p =? 855 then b855 else
 if Z.of_nat p =? 856 then b856 else StqPack.bank p) n.

Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (StqPack.bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;rewrite <- E,Nat2Z.id;reflexivity end);apply T|]
    end. apply T. }
  clear p. intro p. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition latch f t p k o w := id p = k /\ member f p w /\
 f (pg p) (ix p) = Some (RV.Eqn k w true None (RV.resize w (slice (merged t) 8 o w))).
Definition stack t := join 8 1 (ref (tag t)) (ref (epoch t)).
Definition test f q :=
 let t := route q in
 member f (alloc t) 1 /\ member f (payload t) 54 /\ member f (merged t) 8 /\
 latch f t (tag t) (ff q 14) 1 7 /\ latch f t (epoch t) (ff q 13) 0 1 /\
 route_eq f (merged t) 8 (VExprCond (ref (alloc t)) (slice (payload t) 54 39 8) (stack t)).
Lemma checked : fold_right (fun n A => test cache (Z.of_nat n) /\ A) True (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma valid q : 0<=q<64 -> test (row_at cells) q.
Proof.
 intro B. assert (T:test cache q).
 { pose proof (SqNextSignals.lookup_list (fun n => test cache (Z.of_nat n)) _ (Z.to_nat q)
      checked ltac:(apply in_seq;lia)) as A. cbv beta in A. now rewrite Z2Nat.id in A by lia. }
 unfold test,latch,member,route_eq in T |- *. repeat rewrite cached in T. exact T.
Qed.
End LdOwnerPins.
