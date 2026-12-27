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
From Huma Require Import HumaDutNpcDeepBackActive.
Module CsrPathRowDispatch.
Import ReadZero MatchExtract MatchTree.
Lemma allocation d st i : observed d st -> (i<64)%nat ->
 GprIqStage.active st i=true ->
 exists p,(p<7)%nat /\ pick st 1 (GprIqLayout.put i p)=1 /\
 flag st (id (GprIqExclusive.valid p))=true.
Proof.
 intros H I E. pose proof (proj2 (in_seq 64 0 i) ltac:(lia)) as K.
 pose proof (checked _ _ (proj1 (forallb_forall _ _) GprIqActive.valid _ K)) as V.
 pose proof (GprPositivePins.unary_ok _ _ _ _ (proj1 (forallb_forall _ _) GprIqActive.pins _ K)) as T.
 destruct (NpcDeepBackActive.reduced d st _ _ 7 H V eq_refl T E) as (p&P&X).
 rewrite (extract st _ (Z.of_nat p) 1 _ _ V ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat p+1<=7);lia)
   (GprIqActive.member i p P)) in X.
 exists p. split;[exact P|]. split;[exact X|].
 pose proof (MatchFtqBus.same _ _ _ _ _ (GprIqOrder.sent _ _ H p P)) as D.
 change (bitSlice (word st (id (GprIqExclusive.pin p))) (Z.of_nat i) (Z.of_nat i+1)=1) in X.
 apply Z.eqb_eq in X. rewrite Reclaim.extract,D,Z.land_spec in X by lia.
 unfold GprIqOrder.bits in X. destruct (flag st (id (GprIqExclusive.valid p)));[reflexivity|].
 rewrite Z.bits_0,andb_false_r in X. discriminate X.
Qed.
Import ReadZero MatchExtract MatchTree GprIqCompare GprIqExclusive.
Definition bus p :=
 let f:=fun i=>Field 1 (GprIqLayout.full (GprIqRank.linkof (out i p)) 1) in
 Cat (Cat (Cat (f 7%nat) (f 6%nat)) (Cat (f 5%nat) (f 4%nat)))
     (Cat (Cat (f 3%nat) (f 2%nat)) (Cat (f 1%nat) (f 0%nat))).
Definition ps:=[444;455;456;457;459;460]%nat.
Lemma cert : let f:=pages ps in forallb (fun p=>ok f (bus p)) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma gate p : (p<7)%nat -> ReadZero.drives (GprIqExclusive.valid p) 1 (VExprUniOp VUniOr (MatchTree.expr (bus p))).
Proof. intro P. do 7 (destruct p;[vm_compute;reflexivity|]);lia. Qed.
Lemma field p m : (m<8)%nat -> seek (bus p) (Z.of_nat m) 1=Some (Stq.id (out m p),0).
Proof. intro M. do 8 (destruct m;[reflexivity|]);lia. Qed.
Lemma recover d st p : observed d st -> (p<7)%nat ->
 flag st (id (GprIqExclusive.valid p))=true ->
 exists m, RobEnqueue.active st m /\ GprOpIqRoute.owns st m p /\
   p=Z.to_nat (GprIqRank.rank st m).
Proof.
 intros H P E.
 pose proof (checked _ _ (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 7 0 p) ltac:(lia)))) as W.
 destruct (NpcDeepBackActive.reduced d st _ _ 8 H W eq_refl (gate _ P) E) as (m&M&T).
 pose proof (proj1 (proj2 (validated _ _ M P))) as D.
 assert (L:located (Stq.pg (out m p)) (Stq.ix (out m p)) (Stq.id (out m p)) 1) by exact (width_of (GprIqRank.linkof (out m p)) 1 (term m p) D).
 rewrite (MatchExtract.full d st _ (Z.of_nat m) 1 _ H W ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat m+1<=8);lia) (field p m M) (proj1 (PhysicalPc.get _ _ H _ _ _ _ L))) in T.
 apply Z.eqb_eq in T. change (StqWrite.flag_of st (out m p)=true) in T.
 rewrite (GprIqSelect.enabled _ _ H _ _ M P),
  (GprIqRequest.active _ _ H _ M),!andb_true_iff,Z.eqb_eq in T.
 destruct T as [[S F] R].
 assert (A:RobEnqueue.active st m).
 { split;[exact M|]. unfold RobTally.take. rewrite S,(RobSend.ready _ _ H _ M S). reflexivity. }
 exists m. split;[exact A|]. split.
 - exact (GprIqRequest.selected _ _ H _ _ A F P R).
 - rewrite R,Nat2Z.id. reflexivity.
Qed.
End CsrPathRowDispatch.
