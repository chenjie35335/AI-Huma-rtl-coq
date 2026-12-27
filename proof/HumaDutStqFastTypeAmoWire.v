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
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits HumaDutStqFastTypeAmoDecode.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoWrite.
Module StqFastTypeAmoWire.
Import StqFastTypeAmoSlots StqFastTypeAmoCond.
Definition stages:=[
 (Stage (ReadZero.L 27530 620 739) (ReadZero.L 27548 755 284) (ReadZero.L 27577 762 363) (ReadZero.L 348289 764 234));
 (Stage (ReadZero.L 27587 620 740) (ReadZero.L 27605 755 285) (ReadZero.L 27634 762 365) (ReadZero.L 348278 764 236));
 (Stage (ReadZero.L 27644 620 741) (ReadZero.L 27662 755 286) (ReadZero.L 27691 762 367) (ReadZero.L 348062 764 238));
 (Stage (ReadZero.L 27701 620 742) (ReadZero.L 27719 755 287) (ReadZero.L 27748 762 369) (ReadZero.L 348007 764 240));
 (Stage (ReadZero.L 27758 620 743) (ReadZero.L 27775 755 288) (ReadZero.L 27804 762 371) (ReadZero.L 347913 764 242));
 (Stage (ReadZero.L 27814 620 744) (ReadZero.L 27832 755 289) (ReadZero.L 27861 762 373) (ReadZero.L 347875 764 244));
 (Stage (ReadZero.L 27871 620 745) (ReadZero.L 27889 755 290) (ReadZero.L 27918 762 375) (ReadZero.L 347865 764 246));
 (Stage (ReadZero.L 27928 620 746) (ReadZero.L 27946 755 291) (ReadZero.L 27975 762 377) (ReadZero.L 347677 764 248));
 (Stage (ReadZero.L 27985 620 747) (ReadZero.L 28003 755 292) (ReadZero.L 28032 762 379) (ReadZero.L 347564 764 250));
 (Stage (ReadZero.L 28041 620 748) (ReadZero.L 28059 755 293) (ReadZero.L 28088 762 381) (ReadZero.L 347477 764 252));
 (Stage (ReadZero.L 28097 620 749) (ReadZero.L 28115 755 294) (ReadZero.L 28144 762 383) (ReadZero.L 347429 764 254));
 (Stage (ReadZero.L 28154 620 750) (ReadZero.L 28172 755 295) (ReadZero.L 28201 762 385) (ReadZero.L 347417 764 256));
 (Stage (ReadZero.L 28210 620 751) (ReadZero.L 28228 755 296) (ReadZero.L 28257 762 387) (ReadZero.L 347395 764 258));
 (Stage (ReadZero.L 28266 620 752) (ReadZero.L 28284 755 297) (ReadZero.L 28313 762 389) (ReadZero.L 347158 764 260));
 (Stage (ReadZero.L 28324 620 753) (ReadZero.L 28341 755 298) (ReadZero.L 28370 762 391) (ReadZero.L 347082 764 262));
 (Stage (ReadZero.L 28381 620 754) (ReadZero.L 28399 755 299) (ReadZero.L 28428 762 393) (ReadZero.L 346994 764 264));
 (Stage (ReadZero.L 28437 620 755) (ReadZero.L 28456 755 300) (ReadZero.L 28485 762 395) (ReadZero.L 346972 764 266));
 (Stage (ReadZero.L 28494 620 756) (ReadZero.L 28513 755 301) (ReadZero.L 28542 762 397) (ReadZero.L 346959 764 268));
 (Stage (ReadZero.L 28552 620 757) (ReadZero.L 28571 755 302) (ReadZero.L 28600 762 399) (ReadZero.L 346719 764 270));
 (Stage (ReadZero.L 28610 620 758) (ReadZero.L 28630 755 303) (ReadZero.L 28659 762 401) (ReadZero.L 346662 764 272));
 (Stage (ReadZero.L 28669 620 759) (ReadZero.L 28689 755 304) (ReadZero.L 28718 762 403) (ReadZero.L 346566 764 274));
 (Stage (ReadZero.L 28728 620 760) (ReadZero.L 28747 755 305) (ReadZero.L 28776 762 405) (ReadZero.L 346528 764 276));
 (Stage (ReadZero.L 28786 620 761) (ReadZero.L 28805 755 306) (ReadZero.L 28834 762 407) (ReadZero.L 346519 764 278));
 (Stage (ReadZero.L 28844 620 762) (ReadZero.L 28864 755 307) (ReadZero.L 28893 762 409) (ReadZero.L 346320 764 280));
 (Stage (ReadZero.L 28903 620 763) (ReadZero.L 28922 755 308) (ReadZero.L 28951 762 411) (ReadZero.L 346204 764 282));
 (Stage (ReadZero.L 28961 620 764) (ReadZero.L 28978 755 309) (ReadZero.L 29007 762 413) (ReadZero.L 346119 764 284));
 (Stage (ReadZero.L 29017 620 765) (ReadZero.L 29035 755 310) (ReadZero.L 29064 762 415) (ReadZero.L 346072 764 286));
 (Stage (ReadZero.L 29073 620 766) (ReadZero.L 29092 755 311) (ReadZero.L 29121 762 417) (ReadZero.L 346062 764 288));
 (Stage (ReadZero.L 29130 620 767) (ReadZero.L 29149 755 312) (ReadZero.L 29178 762 419) (ReadZero.L 346041 764 290));
 (Stage (ReadZero.L 29188 620 768) (ReadZero.L 29206 755 313) (ReadZero.L 29235 762 421) (ReadZero.L 345804 764 292));
 (Stage (ReadZero.L 29244 620 769) (ReadZero.L 29262 755 314) (ReadZero.L 29291 762 423) (ReadZero.L 345729 764 294));
 (Stage (ReadZero.L 29300 620 770) (ReadZero.L 29319 755 315) (ReadZero.L 29348 762 425) (ReadZero.L 345639 764 296));
 (Stage (ReadZero.L 29358 620 771) (ReadZero.L 29377 755 316) (ReadZero.L 29406 762 427) (ReadZero.L 345615 764 298));
 (Stage (ReadZero.L 29415 620 772) (ReadZero.L 29433 755 317) (ReadZero.L 29462 762 429) (ReadZero.L 345602 764 300));
 (Stage (ReadZero.L 29471 620 773) (ReadZero.L 29489 755 318) (ReadZero.L 29518 762 431) (ReadZero.L 345352 764 302));
 (Stage (ReadZero.L 29528 620 774) (ReadZero.L 29546 755 319) (ReadZero.L 29575 762 433) (ReadZero.L 345296 764 304));
 (Stage (ReadZero.L 29585 620 775) (ReadZero.L 29604 755 320) (ReadZero.L 29633 762 435) (ReadZero.L 345205 764 306));
 (Stage (ReadZero.L 29642 620 776) (ReadZero.L 29660 755 321) (ReadZero.L 29689 762 437) (ReadZero.L 345171 764 308));
 (Stage (ReadZero.L 29698 620 777) (ReadZero.L 29716 755 322) (ReadZero.L 29745 762 439) (ReadZero.L 345164 764 310));
 (Stage (ReadZero.L 29755 620 778) (ReadZero.L 29774 755 323) (ReadZero.L 29803 762 441) (ReadZero.L 344980 764 312));
 (Stage (ReadZero.L 29812 620 779) (ReadZero.L 29831 755 324) (ReadZero.L 29860 762 443) (ReadZero.L 344866 764 314));
 (Stage (ReadZero.L 29869 620 780) (ReadZero.L 29887 755 325) (ReadZero.L 29916 762 445) (ReadZero.L 344782 764 316));
 (Stage (ReadZero.L 29926 620 781) (ReadZero.L 29944 755 326) (ReadZero.L 29973 762 447) (ReadZero.L 344731 764 318));
 (Stage (ReadZero.L 29982 620 782) (ReadZero.L 30000 755 327) (ReadZero.L 30029 762 449) (ReadZero.L 344722 764 320));
 (Stage (ReadZero.L 30038 620 783) (ReadZero.L 30056 755 328) (ReadZero.L 30086 762 451) (ReadZero.L 344706 764 322));
 (Stage (ReadZero.L 30096 620 784) (ReadZero.L 30114 755 329) (ReadZero.L 30144 762 453) (ReadZero.L 344494 764 324));
 (Stage (ReadZero.L 30154 620 785) (ReadZero.L 30172 755 330) (ReadZero.L 30202 762 455) (ReadZero.L 344425 764 326));
 (Stage (ReadZero.L 30212 620 786) (ReadZero.L 30230 755 331) (ReadZero.L 30261 762 457) (ReadZero.L 344339 764 328));
 (Stage (ReadZero.L 30271 620 787) (ReadZero.L 30289 755 332) (ReadZero.L 30320 762 459) (ReadZero.L 344318 764 330));
 (Stage (ReadZero.L 30330 620 788) (ReadZero.L 30348 755 333) (ReadZero.L 30379 762 461) (ReadZero.L 344305 764 332));
 (Stage (ReadZero.L 30389 620 789) (ReadZero.L 30407 755 334) (ReadZero.L 30437 762 463) (ReadZero.L 344070 764 334));
 (Stage (ReadZero.L 30447 620 790) (ReadZero.L 30465 755 335) (ReadZero.L 30494 762 465) (ReadZero.L 344016 764 336));
 (Stage (ReadZero.L 30504 620 791) (ReadZero.L 30522 755 336) (ReadZero.L 30552 762 467) (ReadZero.L 343926 764 338));
 (Stage (ReadZero.L 30561 620 792) (ReadZero.L 30579 755 337) (ReadZero.L 30609 762 469) (ReadZero.L 343892 764 340));
 (Stage (ReadZero.L 30618 620 793) (ReadZero.L 30636 755 338) (ReadZero.L 30665 762 471) (ReadZero.L 343885 764 342));
 (Stage (ReadZero.L 30675 620 794) (ReadZero.L 30692 755 339) (ReadZero.L 30721 762 473) (ReadZero.L 343730 764 344));
 (Stage (ReadZero.L 30731 620 795) (ReadZero.L 30749 755 340) (ReadZero.L 30779 762 475) (ReadZero.L 343618 764 346));
 (Stage (ReadZero.L 30788 620 796) (ReadZero.L 30806 755 341) (ReadZero.L 30836 762 477) (ReadZero.L 343536 764 348));
 (Stage (ReadZero.L 30845 620 797) (ReadZero.L 30863 755 342) (ReadZero.L 30892 762 479) (ReadZero.L 343489 764 350));
 (Stage (ReadZero.L 30902 620 798) (ReadZero.L 30920 755 343) (ReadZero.L 30949 762 481) (ReadZero.L 343477 764 352));
 (Stage (ReadZero.L 30958 620 799) (ReadZero.L 30976 755 344) (ReadZero.L 31006 762 483) (ReadZero.L 343462 764 354));
 (Stage (ReadZero.L 31015 620 800) (ReadZero.L 31033 755 345) (ReadZero.L 31063 762 485) (ReadZero.L 343222 764 356));
 (Stage (ReadZero.L 31073 620 801) (ReadZero.L 31091 755 346) (ReadZero.L 31120 762 487) (ReadZero.L 343150 764 358));
 (Stage (ReadZero.L 31129 620 802) (ReadZero.L 31147 755 347) (ReadZero.L 31176 762 489) (ReadZero.L 343057 764 360))].
Definition item i := nth i stages (hd (Stage (ReadZero.L 27530 620 739) (ReadZero.L 27548 755 284) (ReadZero.L 27577 762 363) (ReadZero.L 348289 764 234)) stages).
Definition pages:=[620;752;755;762;764;852;853]%nat.
Definition test f i :=
 let a:=item i in let w:=root (StqFastTypeAmoWrite.ports i) in
 shape_b f (enable a) 1 && shape_b f w 165 &&
 wired f (result a) (op (enable a)) (op w) (B165.expr (current i)) &&
 good_bus f (bus a) && wired f (dst a) (node 2) (B165.expr (bus a)) (RV.lit 165 0) &&
 ff_b f (cell127 i) (dst a).
Lemma checked : let f:=cache pages in forallb (test f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i : (i<64)%nat ->
 let a:=item i in let w:=root (StqFastTypeAmoWrite.ports i) in
 atwidth (enable a) 1 /\ atwidth w 165 /\
 drives (result a) 165 (VExprCond (op (enable a)) (op w) (B165.expr (current i))) /\
 B165.valid (bus a) /\ drives (dst a) 165 (VExprCond (node 2) (B165.expr (bus a)) (RV.lit 165 0)) /\
 let l:=cell127 i in
 Capture.ff 1 (Tap (id l) 1 None (ReadZero.page l) (idx l)) (t (dst a) 165 127).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 unfold test in X. cbv zeta in X. rewrite !andb_true_iff in X.
 destruct X as [[[[[A B] C] D] E] F].
 apply StqFastTypeAmoCond.mux in C,E.
 refine (conj (size_ok _ _ _ A) (conj (size_ok _ _ _ B) (conj C (conj (bus_ok _ _ D) (conj E _))))).
 split;[reflexivity|]. split;[lia|]. split;[|exact (ff_ok _ _ _ F)].
 split;[exact (width_of _ _ _ E)|cbn;lia].
Qed.
End StqFastTypeAmoWire.
