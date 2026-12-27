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
Module NpcDeepBackGrant.
Import ReadZero NpcDeepPickOneHot NpcDeepIqHistory.
Record path:=Path {nz:link; ready:link; avail:link; a:link; b:link; c:link; f:link; mask:link; last:link}.
Definition lane (l:bool):=
 if l then Path (L 32531 161 137) (L 32690 296 403) (L 32710 333 389)
   (L 32711 339 132) (L 32712 504 478) (L 53169 505 452) (L 53173 338 156)
   (L 53175 324 38) (L 53174 508 450)
 else Path (L 32487 129 350) (L 32600 296 402) (L 32620 333 388)
   (L 32621 339 131) (L 32622 504 477) (L 53146 505 418) (L 53150 307 203)
   (L 53153 296 903) (L 53152 508 416).
Definition permit (l:bool):=Tap 15816 18 (Some (if l then 17 else 16)) 503 723.
Definition emit l:=L (RobExecute.issued l) 510 (if l then 1137 else 1071).
Definition wired l:=let p:=lane l in
 drives (nz p) 1 (VExprUniOp VUniOr (op (source (NpcDeepIqHistory.idx l)))) /\
 atwidth (L 32689 295 78) 1 /\
 drives (ready p) 1 (la (op (nz p)) (node 32689)) /\
 atwidth (avail p) 1 /\ drives (a p) 1 (la (op (ready p)) (op (avail p))) /\
 proper 1 (permit l) /\ drives (b p) 1 (la (op (a p)) (tap_expr 1 (permit l))) /\
 atwidth (L 53168 288 67) 1 /\ drives (c p) 1 (la (node 53168) (op (b p))) /\
 atwidth (f p) 1 /\ drives (last p) 1 (la (op (c p)) (op (f p))) /\
 atwidth (mask p) 1 /\ drives (emit l) 1 (la (op (last p)) (op (mask p))).
Lemma cert l : wired l.
Proof. destruct l;vm_compute;repeat constructor;discriminate. Qed.
Lemma present d st l : observed d st -> flag st (RobExecute.issued l)=true ->
 0<word st (id (source (NpcDeepIqHistory.idx l)))<2^32.
Proof.
 intros H. destruct (cert l) as (O & P & R & V & A & I & B & K & C & U & F & W & T).
 set (p:=lane l) in *.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (proj1 (NpcDeepPickOneHot.cert _ (idxBound l)))) as X.
 set (x:=word st (id (source (NpcDeepIqHistory.idx l)))) in *. destruct X as [X Y].
 assert (Z0:PhysicalGuard.read d st (id (nz p)) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ O). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold rd in Y. rewrite Y.
   change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^32)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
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
 change (flag st (id (emit l))=true -> 0<x<2^32).
 rewrite (ReadRoute.bit_value _ _ _ _ T0),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 intros [[[_ [[[N _] _] _]] _] _]. lia.
Qed.
Theorem selected d st l : observed d st -> flag st (RobExecute.issued l)=true ->
 exists i,(i<32)%nat /\ pick st 1 (NpcDeepIqLayout.take (NpcDeepIqHistory.idx l) i)=1.
Proof.
 intros H A. destruct (NpcDeepBackLeast.marked _ 32 (present _ _ _ H A)) as (i&I&E).
 exists i. split;[exact I|].
 change (Z.testbit (Z.land (word st (id (source (NpcDeepIqHistory.idx l)))) ((-word st (id (source (NpcDeepIqHistory.idx l)))) mod 2^32)) (Z.of_nat i)=true) in E.
 rewrite <- (data _ _ _ H (idxBound l)),<- Reclaim.extract in E by lia.
 exact (proj1 (Z.eqb_eq _ _) E).
Qed.
End NpcDeepBackGrant.
