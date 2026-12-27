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
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutMatchDiagTrace.
Module StqFastTypeAmoExpose.
Import StqFastTypeAmoSlots.
Local Opaque current compact fresh.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma one b n k : B165.valid b -> 0<=n<B165.width b ->
 whole b n k=true -> data st b n -> word st k=1.
Proof.
 intros V N R M. unfold whole in R. destruct (B165.field b n 1) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) eqn:O;try discriminate. apply Z.eqb_eq in R.
 pose proof (B165.slice d st b n 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,R in Y.
 rewrite <- Y. apply Z.eqb_eq. rewrite Reclaim.extract by lia. exact M.
Qed.
Lemma row_value i : (i<64)%nat -> data st (current i) 127 -> word st (id (cell127 i))=1.
Proof.
 intro I. destruct (row _ I) as [[V B] T]. exact (one _ 127 _ V ltac:(lia) T).
Qed.
Lemma packet i : (i<8)%nat -> data st (compact i) 130 -> word st (line i)=1.
Proof.
 intro I. destruct (lane _ I) as [[V B] T]. exact (one _ 130 _ V ltac:(lia) T).
Qed.
Lemma new i : (i<4)%nat -> data st (fresh i) 127 -> Z.testbit (word st (source i)) 130=true.
Proof.
 intros I M. destruct (input_port _ I) as [[V B] T]. unfold shifted in T.
 destruct (B165.field _ _ _) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) as [o|] eqn:O;try discriminate. rewrite andb_true_iff,!Z.eqb_eq in T.
 destruct T as [-> R].
 pose proof (B165.slice d st _ 123 42 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,R in Y.
 pose proof (f_equal (fun z=>Z.testbit z 4) Y) as Z.
 cbv beta in Z. rewrite !MatchDiagTrace.slice_bits in Z by lia.
 exact (eq_trans (eq_sym Z) M).
Qed.
End Logic.
End StqFastTypeAmoExpose.
