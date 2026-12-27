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
From Huma Require Import HumaDutGprOpSelect.
Module GprOpMux.
Import GprOpSelect.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma cmp p l c : atwidth (ty p) 5 -> word st (id (ty p))=3 ->
 eq3 p l c -> 0<=c<32 -> c<>3 -> B (id l) false.
Proof.
 intros W Y D V K. pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as R. rewrite Y in R.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
 change (value 1 (Z.land ((Z.b2z (3 =? c mod 32) mod 2) mod 2) 1)=value 1 0).
 rewrite (Z.mod_small _ _ V),(proj2 (Z.eqb_neq 3 c) ltac:(lia)). reflexivity.
Qed.
Lemma empty p : verified p -> word st (id (ty p))=3 ->
 ev d st (choice p)=value 12 0.
Proof.
 intros (W & _ & _ & D0 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11) X.
 pose proof (cmp _ _ _ W X D0 ltac:(lia) ltac:(lia)) as A0.
 pose proof (cmp _ _ _ W X D1 ltac:(lia) ltac:(lia)) as A1.
 pose proof (cmp _ _ _ W X D2 ltac:(lia) ltac:(lia)) as A2.
 pose proof (cmp _ _ _ W X D3 ltac:(lia) ltac:(lia)) as A3.
 pose proof (cmp _ _ _ W X D4 ltac:(lia) ltac:(lia)) as A4.
 pose proof (cmp _ _ _ W X D5 ltac:(lia) ltac:(lia)) as A5.
 pose proof (cmp _ _ _ W X D6 ltac:(lia) ltac:(lia)) as A6.
 pose proof (cmp _ _ _ W X D7 ltac:(lia) ltac:(lia)) as A7.
 pose proof (cmp _ _ _ W X D8 ltac:(lia) ltac:(lia)) as A8.
 pose proof (cmp _ _ _ W X D9 ltac:(lia) ltac:(lia)) as A9.
 pose proof (cmp _ _ _ W X D10 ltac:(lia) ltac:(lia)) as A10.
 pose proof (cmp _ _ _ W X D11 ltac:(lia) ltac:(lia)) as A11.
 unfold ev,choice,join,op,node,RV.cast. cbn [evalExpr sfbits].
 unfold PhysicalGuard.read in *. now rewrite A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11.
Qed.
Lemma select p : routed d st -> verified p -> word st (id (ty p))=3 ->
 word st (id (result p))=1.
Proof.
 intros I T Y. pose proof (empty _ T Y) as Q. destruct T as (_ & A & D & _).
 destruct (I _ _ _ A) as [v V].
 assert (V1:0<=1<2^5) by lia. refine (MatchFtqBus.same d st _ _ _ (conj V1 _)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,tree,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in Q. unfold rd in V. rewrite Q,V. reflexivity.
Qed.
End Circuit.
End GprOpMux.
