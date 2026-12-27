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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackReady.
Module NpcDeepBackFf.
Import ReadZero GprPermitFast WbRobMask NpcDeepBackReady NpcDeepIqStage.
Record row := Row {keep:link; kept:link; add:link; open_:link; pass:link; allow:link; accepted:link; reset:link}.
Definition ps:=[288;510;512;643;648;767;768;775]%nat.
Definition rows:=[Row (L 32856 510 1105) (L 32857 512 50) (L 32858 643 774) (L 53168 288 67) (L 32859 648 106) (L 32860 767 760) (L 32861 768 452) (L 339642 775 305);
Row (L 32916 510 1106) (L 32917 512 51) (L 32918 643 775) (L 53168 288 67) (L 32919 648 107) (L 32920 767 761) (L 32921 768 453) (L 339275 775 306);
Row (L 32976 510 1107) (L 32977 512 52) (L 32978 643 776) (L 53168 288 67) (L 32979 648 108) (L 32980 767 762) (L 32981 768 454) (L 339081 775 307);
Row (L 33035 510 1108) (L 33036 512 53) (L 33037 643 777) (L 53168 288 67) (L 33038 648 109) (L 33039 767 763) (L 33040 768 455) (L 336435 775 308);
Row (L 33096 510 1109) (L 33097 512 54) (L 33098 643 778) (L 53168 288 67) (L 33100 648 110) (L 33101 767 764) (L 33102 768 456) (L 335339 775 309);
Row (L 33158 510 1110) (L 33159 512 55) (L 33161 643 779) (L 53168 288 67) (L 33162 648 111) (L 33163 767 765) (L 33164 768 457) (L 334696 775 310);
Row (L 33220 510 1111) (L 33221 512 56) (L 33222 643 780) (L 53168 288 67) (L 33223 648 112) (L 33224 767 766) (L 33225 768 458) (L 334303 775 311);
Row (L 33281 510 1112) (L 33282 512 57) (L 33283 643 781) (L 53168 288 67) (L 33284 648 113) (L 33285 767 767) (L 33286 768 459) (L 334068 775 312);
Row (L 33343 510 1113) (L 33344 512 58) (L 33345 643 782) (L 53168 288 67) (L 33346 648 114) (L 33347 767 768) (L 33348 768 460) (L 333932 775 313);
Row (L 33405 510 1114) (L 33406 512 59) (L 33407 643 783) (L 53168 288 67) (L 33408 648 115) (L 33409 767 769) (L 33410 768 461) (L 331244 775 314);
Row (L 33466 510 1115) (L 33467 512 60) (L 33468 643 784) (L 53168 288 67) (L 33469 648 116) (L 33470 767 770) (L 33471 768 462) (L 330610 775 315);
Row (L 33526 510 1116) (L 33527 512 61) (L 33528 643 785) (L 53168 288 67) (L 33529 648 117) (L 33530 767 771) (L 33531 768 463) (L 329713 775 316);
Row (L 33587 510 1117) (L 33588 512 62) (L 33589 643 786) (L 53168 288 67) (L 33590 648 118) (L 33591 767 772) (L 33592 768 464) (L 329389 775 317);
Row (L 33647 510 1118) (L 33648 512 63) (L 33649 643 787) (L 53168 288 67) (L 33650 648 119) (L 33651 767 773) (L 33652 768 465) (L 329205 775 318);
Row (L 33706 510 1119) (L 33707 512 64) (L 33708 643 788) (L 53168 288 67) (L 33710 648 120) (L 33711 767 774) (L 33712 768 466) (L 325921 775 319);
Row (L 33766 510 1120) (L 33767 512 65) (L 33768 643 789) (L 53168 288 67) (L 33769 648 121) (L 33770 767 775) (L 33771 768 467) (L 325165 775 320);
Row (L 33825 510 1121) (L 33826 512 66) (L 33827 643 790) (L 53168 288 67) (L 33828 648 122) (L 33829 767 776) (L 33830 768 468) (L 324219 775 321);
Row (L 33885 510 1122) (L 33886 512 67) (L 33887 643 791) (L 53168 288 67) (L 33888 648 123) (L 33889 767 777) (L 33890 768 469) (L 323879 775 322);
Row (L 33944 510 1123) (L 33945 512 68) (L 33946 643 792) (L 53168 288 67) (L 33947 648 124) (L 33948 767 778) (L 33949 768 470) (L 323687 775 323);
Row (L 34004 510 1124) (L 34005 512 69) (L 34006 643 793) (L 53168 288 67) (L 34008 648 125) (L 34009 767 779) (L 34010 768 471) (L 321076 775 324);
Row (L 34065 510 1125) (L 34066 512 70) (L 34067 643 794) (L 53168 288 67) (L 34068 648 126) (L 34069 767 780) (L 34070 768 472) (L 319654 775 325);
Row (L 34125 510 1126) (L 34126 512 71) (L 34127 643 795) (L 53168 288 67) (L 34128 648 127) (L 34129 767 781) (L 34130 768 473) (L 318809 775 326);
Row (L 34185 510 1127) (L 34186 512 72) (L 34187 643 796) (L 53168 288 67) (L 34188 648 128) (L 34189 767 782) (L 34190 768 474) (L 318396 775 327);
Row (L 34244 510 1128) (L 34245 512 73) (L 34246 643 797) (L 53168 288 67) (L 34247 648 129) (L 34248 767 783) (L 34249 768 475) (L 318153 775 328);
Row (L 34304 510 1129) (L 34305 512 74) (L 34306 643 798) (L 53168 288 67) (L 34308 648 130) (L 34309 767 784) (L 34310 768 476) (L 317970 775 329);
Row (L 34365 510 1130) (L 34366 512 75) (L 34367 643 799) (L 53168 288 67) (L 34368 648 131) (L 34369 767 785) (L 34370 768 477) (L 314358 775 330);
Row (L 34424 510 1131) (L 34425 512 76) (L 34426 643 800) (L 53168 288 67) (L 34427 648 132) (L 34428 767 786) (L 34429 768 478) (L 313717 775 331);
Row (L 34484 510 1132) (L 34485 512 77) (L 34486 643 801) (L 53168 288 67) (L 34487 648 133) (L 34488 767 787) (L 34489 768 479) (L 312850 775 332);
Row (L 34544 510 1133) (L 34545 512 78) (L 34546 643 802) (L 53168 288 67) (L 34547 648 134) (L 34548 767 788) (L 34549 768 480) (L 312534 775 333);
Row (L 34604 510 1134) (L 34605 512 79) (L 34606 643 803) (L 53168 288 67) (L 34608 648 135) (L 34609 767 789) (L 34610 768 481) (L 312355 775 334);
Row (L 34664 510 1135) (L 34665 512 80) (L 34667 643 804) (L 53168 288 67) (L 34668 648 136) (L 34669 767 790) (L 34670 768 482) (L 309033 775 335);
Row (L 34726 510 1136) (L 34727 512 81) (L 34728 643 805) (L 53168 288 67) (L 34729 648 137) (L 34730 767 791) (L 34731 768 483) (L 308235 775 336)].

Definition state i := nth i rows (Row z z z z z z z z).
Definition occ i:=valid (at_row i).
Definition enabled:=L 53168 288 67.
Definition wired (f:lookup_fn) l a b c :=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast n (VExprCond x y z)) m)) =>
    (k=?id l) && (w=?1) && same n (RV.num 1) && same m (RV.lit 1 (2^1-1)) &&
     same x a && same y b && same z c
 | _=>false end.
Lemma mux ps l a b c : wired (cache ps) l a b c=true ->
 drives l 1 (VExprCond a b c).
Proof.
 unfold wired,drives. rewrite cache_ok.
 destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
 destruct e;try discriminate. repeat match goal with
 | |- context [match ?x with _=>_ end] => is_var x;destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> ->] A] B] C] D] E].
 now rewrite (same_ok _ _ A),(same_ok _ _ B),(same_ok _ _ C),(same_ok _ _ D),(same_ok _ _ E).
Qed.

Definition ff_b (f:lookup_fn) k l :=
 match f (ReadZero.page k) (idx k) with
 | Some (RV.Eqn j 1 true None e) => (j=?id k) && same e (RV.resize 1 (op l))
 | _=>false end.
Lemma save ps k l : ff_b (cache ps) k l=true -> saves k 1 l.
Proof.
 unfold ff_b,saves. rewrite cache_ok.
 destruct (row_at _ _ _) as [[j n c a e]|];try discriminate.
 destruct n as [|[p|p|]|];try discriminate. destruct c,a;try discriminate.
 rewrite andb_true_iff,Z.eqb_eq. intros [-> E]. now rewrite (same_ok _ _ E).
Qed.
Definition check f i:=let p:=state i in
 shape_b f (occ i) 1 && shape_b f (keep p) 1 &&
 drives_b f (kept p) 1 (la (op (occ i)) (op (keep p))) &&
 drives_b f (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) &&
 shape_b f (allow p) 1 && drives_b f (pass p) 1 (la (op (add p)) (op enabled)) &&
 drives_b f (accepted p) 1 (la (op (pass p)) (op (allow p))) &&
 wired f (reset p) (node 2) (op (accepted p)) (RV.lit 1 0) &&
 ff_b f (occ i) (reset p).
Definition pages:=(642%nat::854%nat::855%nat::288%nat::ps).
Lemma cert : let f:=cache pages in forallb (check f) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<32)%nat -> let p:=state i in
 atwidth (occ i) 1 /\ atwidth (keep p) 1 /\
 drives (kept p) 1 (la (op (occ i)) (op (keep p))) /\
 drives (add p) 1 (VExprBinOp VBinLOr (op (kept p)) (op (we (cell i)))) /\
 atwidth (allow p) 1 /\ drives (pass p) 1 (la (op (add p)) (op enabled)) /\
 drives (accepted p) 1 (la (op (pass p)) (op (allow p))) /\
 drives (reset p) 1 (ReadZero.keep 1 (op (accepted p))) /\
 saves (occ i) 1 (reset p).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 32 0 i) ltac:(lia))) as T.
 unfold check in T. rewrite !andb_true_iff in T. destruct T as ((((((((A&B)&C)&D)&E)&F)&G)&J)&K).
 refine (conj (GprPositiveMask.width _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.extract _ _ _ _ D) _)).
 refine (conj (GprPositiveMask.width _ _ _ E) (conj (GprPositiveMask.extract _ _ _ _ F) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ G) (conj (mux _ _ _ _ _ J) (save _ _ _ K))).
Qed.
End NpcDeepBackFf.
