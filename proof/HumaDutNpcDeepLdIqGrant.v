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
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdPulse HumaDutNpcDeepLdLine HumaDutNpcDeepLdSample HumaDutNpcDeepLdIqLayout HumaDutRobDoneExecute.
Module NpcDeepLdIqGrant.
Import ReadZero NpcDeepLdIqOneHot.
Record path:=Path {nz:link; ready:link; avail:link; a:link; b:link; c:link; f:link; mask:link; last:link}.
Definition index r:=if Stq.id (NpcDeepLdLine.ok r)=?53001 then 0%nat else
 if Stq.id (NpcDeepLdLine.ok r)=?52981 then 1%nat else if Stq.id (NpcDeepLdLine.ok r)=?52961 then 2%nat else 3%nat.
Definition lane l:=nth l [Path (L 22160 247 103) (L 22775 296 395) (L 22795 462 85) (L 22796 465 45) (L 22797 504 470) (L 53002 505 180) (L 53006 465 52) (L 53008 456 566) (L 53007 508 183);
Path (L 22145 195 24) (L 22615 296 394) (L 22635 449 30) (L 22636 451 614) (L 22637 504 469) (L 52982 505 146) (L 52986 451 621) (L 52988 442 498) (L 52987 508 150);
Path (L 22130 161 125) (L 22456 296 393) (L 22476 428 208) (L 22477 433 31) (L 22478 504 468) (L 52962 505 112) (L 52966 433 38) (L 52968 419 922) (L 52967 508 117);
Path (L 22113 129 341) (L 22298 296 392) (L 22318 408 74) (L 22319 415 35) (L 22320 504 467) (L 52941 505 78) (L 52945 415 42) (L 52948 402 552) (L 52947 508 83)] (Path (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition permit l:=Tap 15816 18 (Some (9-Z.of_nat l)) 503 723.
Definition emit l:=nth l [(L 53009 510 838);(L 52989 510 805);(L 52969 510 772);(L 52949 510 738)] (L 0 0 0).
Lemma port r:In r NpcDeepLdLine.ports -> (index r <4)%nat /\
 NpcDeepLdPulse.push (NpcDeepLdPulse.route r)=emit (index r) /\
 id (NpcDeepLdPulse.channel (NpcDeepLdPulse.route r))=NpcDeepLdIqLayout.arg (index r).
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat constructor. Qed.
Definition wired l:=let p:=lane l in
 drives (nz p) 1 (VExprUniOp VUniOr (op (source l))) /\
 atwidth (L 32689 295 78) 1 /\
 drives (ready p) 1 (la (op (nz p)) (node 32689)) /\
 atwidth (avail p) 1 /\ drives (a p) 1 (la (op (ready p)) (op (avail p))) /\
 proper 1 (permit l) /\ drives (b p) 1 (la (op (a p)) (tap_expr 1 (permit l))) /\
 atwidth (L 53168 288 67) 1 /\ drives (c p) 1 (la (node 53168) (op (b p))) /\
 atwidth (f p) 1 /\ drives (last p) 1 (la (op (c p)) (op (f p))) /\
 atwidth (mask p) 1 /\ drives (emit l) 1 (la (op (last p)) (op (mask p))).
Lemma cert l : (l<4)%nat -> wired l.
Proof. intro I. do 4 (destruct l;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma present d st l : observed d st -> (l<4)%nat -> flag st (id (emit l))=true ->
 0<word st (id (source l))<2^64.
Proof.
 intros H L0. destruct (cert l L0) as (O & P & R & V & A & I & B & K & C & U & F & W & T).
 set (p:=lane l) in *.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 (NpcDeepLdIqOneHot.cert _ L0))) as X.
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
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T F0 (tap_bit _ _ H _ _ _ W)) as T0.
 change (flag st (id (emit l))=true -> 0<x<2^64).
 rewrite (ReadRoute.bit_value _ _ _ _ T0),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 intros [[[_ [[[N _] _] _]] _] _]. lia.
Qed.
Theorem selected d st l : observed d st -> (l<4)%nat -> flag st (id (emit l))=true ->
 exists i,(i<64)%nat /\ pick st 1 (NpcDeepLdIqLayout.take l i)=1.
Proof.
 intros H L0 A. destruct (NpcDeepBackLeast.marked _ 64 (present _ _ _ H L0 A)) as (i&I&E).
 exists i. split;[exact I|].
 change (Z.testbit (Z.land (word st (id (source l))) ((-word st (id (source l))) mod 2^64)) (Z.of_nat i)=true) in E.
 rewrite <- (data _ _ _ H L0),<- Reclaim.extract in E by lia.
 exact (proj1 (Z.eqb_eq _ _) E).
Qed.
End NpcDeepLdIqGrant.
