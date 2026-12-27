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
 HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqCompare HumaDutNpcDeepLdIqSelect HumaDutNpcDeepLdIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqRequest HumaDutRobDoneSend.
Module NpcDeepLdIqDispatch.
Import ReadZero MatchExtract MatchTree NpcDeepLdIqCompare NpcDeepLdIqExclusive.
Definition bus p :=
 let f:=fun i=>Field 1 (NpcDeepLdIqLayout.full (NpcDeepLdIqRank.linkof (out i p)) 1) in
 Cat (Cat (Cat (f 7%nat) (f 6%nat)) (Cat (f 5%nat) (f 4%nat)))
     (Cat (Cat (f 3%nat) (f 2%nat)) (Cat (f 1%nat) (f 0%nat))).
Definition ps:=[444;456;459;460]%nat.
Lemma cert : let f:=pages ps in forallb (fun p=>ok f (bus p)) (seq 0 6)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma gate p : (p<6)%nat -> ReadZero.drives (NpcDeepLdIqExclusive.valid p) 1 (VExprUniOp VUniOr (MatchTree.expr (bus p))).
Proof. intro P. do 6 (destruct p;[vm_compute;reflexivity|]);lia. Qed.
Lemma field p m : (m<8)%nat -> seek (bus p) (Z.of_nat m) 1=Some (Stq.id (out m p),0).
Proof. intro M. do 8 (destruct m;[reflexivity|]);lia. Qed.
Lemma recover d st p : observed d st -> (p<6)%nat ->
 flag st (id (NpcDeepLdIqExclusive.valid p))=true ->
 exists m, RobEnqueue.active st m /\ NpcDeepLdIqRoute.owns st m p /\
   p=Z.to_nat (NpcDeepLdIqRank.rank st m) /\ StqWrite.flag_of st (NpcDeepLdIqRequest.fire m)=true.
Proof.
 intros H P E.
 pose proof (checked _ _ (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 6 0 p) ltac:(lia)))) as W.
 destruct (NpcDeepLdIqAllocated.reduced d st _ _ 8 H W eq_refl (gate _ P) E) as (m&M&T).
 pose proof (proj1 (proj2 (validated _ _ M P))) as D.
 assert (L:located (Stq.pg (out m p)) (Stq.ix (out m p)) (Stq.id (out m p)) 1) by exact (width_of (NpcDeepLdIqRank.linkof (out m p)) 1 (term m p) D).
 rewrite (MatchExtract.full d st _ (Z.of_nat m) 1 _ H W ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat m+1<=8);lia) (field p m M) (proj1 (PhysicalPc.get _ _ H _ _ _ _ L))) in T.
 apply Z.eqb_eq in T. change (StqWrite.flag_of st (out m p)=true) in T.
 rewrite (NpcDeepLdIqSelect.enabled _ _ H _ _ M P),
  (NpcDeepLdIqRequest.active _ _ H _ M),!andb_true_iff,Z.eqb_eq in T.
 destruct T as [[S F] R].
 assert (A:RobEnqueue.active st m).
 { split;[exact M|]. unfold RobTally.take. rewrite S,(RobSend.ready _ _ H _ M S). reflexivity. }
 exists m. split;[exact A|]. split.
 - exact (NpcDeepLdIqRequest.selected _ _ H _ _ A F P R).
 - split;[rewrite R,Nat2Z.id;reflexivity|exact F].
Qed.
End NpcDeepLdIqDispatch.
