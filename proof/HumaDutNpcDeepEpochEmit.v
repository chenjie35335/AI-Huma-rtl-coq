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
From Huma Require Import HumaDutNpcDeepBackReady HumaDutNpcDeepBackFf HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutGprIqMask HumaDutMatchFtqLogic.
From Huma Require Import HumaDutArbGate.
Module NpcDeepEpochEmit.
Import ReadZero NpcDeepPickOneHot NpcDeepIqHistory NpcDeepBackGrant MatchFtqBus.
Definition grant l:=b (lane l).
Definition picks l:=out (NpcDeepIqHistory.idx l).
Definition granted (l:bool):=if l then L 32713 505 451 else L 32623 505 417.
Lemma mask l : drives (granted l) 32 (VExprBinOp VBinBAnd (op (picks l)) (Arb.fill (op (grant l)))).
Proof. destruct l;vm_compute;reflexivity. Qed.
Section Rule.
Variables d st:State.
Hypothesis H:observed d st.
Lemma given l : flag st (RobExecute.issued l)=true -> flag st (id (grant l))=true.
Proof.
 destruct (cert l) as (O & P & R & V & A & I & B & K & C & U & F & W & T).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) as Z0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K) Z0) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T F0 (tap_bit _ _ H _ _ _ W)) as T0.
 change (flag st (id (emit l))=true -> flag st (id (b (lane l)))=true).
 rewrite (ReadRoute.bit_value _ _ _ _ T0),!andb_true_iff. tauto.
Qed.
Definition bits l:=if flag st (id (grant l)) then 2^32-1 else 0.
Definition value_mask l:=Z.land (word st (id (picks l))) (bits l).
Lemma channel l : good d st 32 (op (granted l)) (value_mask l).
Proof.
 pose proof (mask l) as T.
 assert (A:atwidth (picks l) 32 /\ atwidth (grant l) 1) by (destruct l;vm_compute;auto).
 pose proof (ArbGate.expand d st (op (grant l)) _ (tap_bit _ _ H _ _ _ (proj2 A))) as Y.
 assert (Q:good d st 32 (Arb.fill (op (grant l))) (bits l)).
 { unfold bits. destruct (flag st (id (grant l)));split;try lia;exact Y. }
 exact (wiring _ _ H _ _ _ _ _ _ T ltac:(lia) (clear_bits d st 32 ltac:(lia) (op (picks l)) _ _ _
   (PhysicalPc.get _ _ H _ _ _ _ (proj1 A)) Q)).
Qed.
Lemma fired l i : flag st (RobExecute.issued l)=true -> (i<32)%nat ->
 pick st 1 (NpcDeepIqLayout.take (NpcDeepIqHistory.idx l) i)=1 ->
 Z.testbit (word st 32714) (Z.of_nat i)=true.
Proof.
 intros E I T.
 assert (B:drives (L 32714 508 449) 32 (VExprBinOp VBinBOr (op (granted false)) (op (granted true)))) by (vm_compute;reflexivity).
 pose proof (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
    (set_bits _ _ 32 ltac:(lia) _ _ _ _ (channel false) (channel true)))) as Y.
 change (bitSlice (word st (id (picks l))) (Z.of_nat i) (Z.of_nat i+1)=1) in T.
 apply Z.eqb_eq in T. rewrite Reclaim.extract in T by lia.
 assert (U:Z.testbit (value_mask l) (Z.of_nat i)=true).
 { unfold value_mask,bits. rewrite (given _ E),Z.land_spec,T,andb_true_l.
   change (Z.testbit (Z.ones 32) (Z.of_nat i)=true). apply Z.ones_spec_low;lia. }
 change (Z.testbit (word st (id (L 32714 508 449))) (Z.of_nat i)=true).
 rewrite Y,Z.lor_spec. destruct l;rewrite U;auto using orb_true_r.
Qed.
End Rule.
End NpcDeepEpochEmit.
