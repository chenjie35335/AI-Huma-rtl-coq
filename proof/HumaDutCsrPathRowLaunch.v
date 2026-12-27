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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutNpcDeepBackLeast.
Module CsrPathRowLaunch.
Import ReadZero GprIqOneHot.
Record path:=Path {nz:link; ready:link; avail:link; a:link; b:link; c:link; f:link; last:link}.
Definition z:=L 0 0 0.
Definition lane l:=nth l [
Path (L 15897 129 146) (L 16306 296 386) (L 16326 407 364) (L 16327 415 19) (L 16328 504 461) (L 52770 504 892) (L 52774 415 26) (L 52775 507 242);
Path (L 15913 161 121) (L 16465 296 387) (L 16485 428 109) (L 16486 433 12) (L 16487 504 462) (L 52806 504 927) (L 52810 433 19) (L 52811 507 278);
Path (L 15992 195 19) (L 16624 296 388) (L 16644 448 223) (L 16645 451 592) (L 16646 504 463) (L 52842 504 962) (L 52846 451 599) (L 52847 507 313);
Path (L 16071 247 97) (L 16781 296 389) (L 16801 461 204) (L 16802 465 22) (L 16803 504 464) (L 52879 504 997) (L 52883 465 29) (L 52884 507 348);
Path (L 16085 268 366) (L 16939 296 390) (L 16958 477 121) (L 16959 481 711) (L 16960 504 465) (L 52900 505 9) (L 52904 481 718) (L 52905 508 16);
Path (L 16166 285 82) (L 17094 296 391) (L 17114 492 381) (L 17115 501 119) (L 17116 504 466) (L 52921 505 44) (L 52925 501 126) (L 52926 508 50)] (Path z z z z z z z z).
Definition permit l:=Tap 15816 18 (Some (Z.of_nat l)) 503 723.
Definition emit l:=id (last (lane l)).
Definition wired l:=let p:=lane l in
 drives (nz p) 1 (VExprUniOp VUniOr (op (source l))) /\
 atwidth (L 32689 295 78) 1 /\
 drives (ready p) 1 (la (op (nz p)) (node 32689)) /\
 atwidth (avail p) 1 /\ drives (a p) 1 (la (op (ready p)) (op (avail p))) /\
 proper 1 (permit l) /\ drives (b p) 1 (la (op (a p)) (tap_expr 1 (permit l))) /\
 atwidth (L 53168 288 67) 1 /\ drives (c p) 1 (la (node 53168) (op (b p))) /\
 atwidth (f p) 1 /\ drives (last p) 1 (la (op (c p)) (op (f p))).
Definition checked_b cache l:=let p:=lane l in
 GprPositivePins.unary cache (nz p) false (op (source l)) &&
 shape_b cache (L 32689 295 78) 1 &&
 drives_b cache (ready p) 1 (la (op (nz p)) (node 32689)) &&
 shape_b cache (avail p) 1 && drives_b cache (a p) 1 (la (op (ready p)) (op (avail p))) &&
 proper_b cache (permit l) && drives_b cache (b p) 1 (la (op (a p)) (tap_expr 1 (permit l))) &&
 shape_b cache (L 53168 288 67) 1 && drives_b cache (c p) 1 (la (node 53168) (op (b p))) &&
 shape_b cache (f p) 1 && drives_b cache (last p) 1 (la (op (c p)) (op (f p))).
Definition ps:=[129;161;195;247;268;285;288;295;296;407;415;428;433;448;451;461;465;477;481;492;501;503;504;505;507;508]%nat.
Lemma cert_rows : let c:=WbRobMask.cache ps in forallb (checked_b c) (seq 0 6)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires l : (l<6)%nat -> wired l.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert_rows _ (proj2 (in_seq 6 0 l) ltac:(lia))) as W.
 unfold checked_b in W. remember (WbRobMask.cache ps) as f in W. rewrite !andb_true_iff in W. subst f.
 destruct W as [[[[[[[[[[A B] C] D] E] F] G] H] J] K] M].
 apply proper_ok in F. unfold proper1,WbRobMask.shape in F. rewrite WbRobMask.cache_ok in F.
 unfold wired.
 refine (conj (GprPositivePins.unary_ok _ _ _ _ A) (conj (GprPositiveMask.width _ _ _ B) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ C) (conj (GprPositiveMask.width _ _ _ D) _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ E) (conj F _)).
 refine (conj (GprPositiveMask.extract _ _ _ _ G) (conj (GprPositiveMask.width _ _ _ H) _)).
 exact (conj (GprPositiveMask.extract _ _ _ _ J) (conj (GprPositiveMask.width _ _ _ K)
    (GprPositiveMask.extract _ _ _ _ M))).
Qed.
Lemma present d st l : observed d st -> (l<6)%nat -> flag st (emit l)=true ->
 0<word st (id (source l))<2^64.
Proof.
 intros H J. destruct (wires l J) as (O & P & R & V & A & I & B & K & C & U & F ).
 set (p:=lane l) in *.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 (GprIqOneHot.cert _ J))) as X.
 set (x:=word st (id (source l))) in *. destruct X as [X Y].
 assert (Z0:PhysicalGuard.read d st (id (nz p)) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ O). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in Y. rewrite Y.
   change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^64)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ R Z0 (tap_bit _ _ H _ _ _ P)) as R0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ A R0 (tap_bit _ _ H _ _ _ V)) as A0.
 destruct (good_tap d st H 1 _ ltac:(lia) I) as [L E].
 destruct (bool1 _ L) as [v Q]. rewrite Q in E.
 assert (B0:PhysicalGuard.read d st (id (b p))
   (negb (x=?0) && flag st 32689 && flag st (id (avail p)) && v)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,la,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in E. rewrite E. unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in A0. rewrite A0. cbn [ReadZero.id].
   destruct (negb (x=?0) && flag st 32689 && flag st (id (avail p))),v;reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K) B0) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 change (flag st (id (last p))=true -> 0<x<2^64).
 rewrite (ReadRoute.bit_value _ _ _ _ F0),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 intros [[_ [[[N _] _] _]] _]. lia.
Qed.
Theorem selected d st l : observed d st -> (l<6)%nat -> flag st (emit l)=true ->
 exists i,(i<64)%nat /\ pick st 1 (GprIqLayout.take l i)=1.
Proof.
 intros H J A. destruct (NpcDeepBackLeast.marked _ 64 (present _ _ _ H J A)) as (i&I&E).
 exists i. split;[exact I|].
 change (Z.testbit (Z.land (word st (id (source l))) ((-word st (id (source l))) mod 2^64)) (Z.of_nat i)=true) in E.
 rewrite <- (data _ _ _ H J),<- Reclaim.extract in E by lia.
 exact (proj1 (Z.eqb_eq _ _) E).
Qed.
End CsrPathRowLaunch.
