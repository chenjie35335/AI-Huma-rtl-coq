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
From Huma Require Import HumaDutStqFastTypeQBSingleReady HumaDutStqFastTypeQBSingleFf HumaDutStqFastTypeQBSingleRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepPickOneHot HumaDutGprIqMask HumaDutMatchFtqLogic.
From Huma Require Import HumaDutArbGate.
From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqStaStage.
Module StqFastTypeQBSingleEmit.
Import ReadZero MatchFtqBus StqFastTypeQBWidthSelect.
Definition picks:=issue.
Definition grant l:=nth l [(ReadZero.L 27132 504 471);(ReadZero.L 27290 504 472);(ReadZero.L 27448 504 473)] (L 0 0 0).
Definition granted l:=nth l [(ReadZero.L 27133 505 213);(ReadZero.L 27291 505 247);(ReadZero.L 27449 505 281)] (L 0 0 0).
Lemma mask l : (l<3)%nat -> drives (granted l) 64 (VExprBinOp VBinBAnd (op (picks l)) (Arb.double 32 (Arb.fill (op (grant l))))).
Proof. do 3 (destruct l;[vm_compute;reflexivity|]);lia. Qed.
Section Rule.
Variables d st:State.
Hypothesis H:observed d st.
Lemma down a b c : drives a 1 (VExprBinOp VBinLAnd (op b) (op c)) -> atwidth b 1 -> atwidth c 1 ->
 flag st (id a)=true -> flag st (id b)=true /\ flag st (id c)=true.
Proof.
 intros A B C. rewrite <- andb_true_iff, (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ A
  (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ C))). auto.
Qed.
Lemma given p : StqStaStage.member_port p -> StqWrite.flag_of st (StqStaStage.advance p)=true ->
 flag st (id (grant (StqFastTypeAmoCause.port p)))=true.
Proof.
 intros [<-|[<-|[<-|[]]]] E.
 - pose proof (proj1 (down (ReadZero.L 53029 510 871) (ReadZero.L 53027 508 216) (ReadZero.L 53028 402 663) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53027 508 216) (ReadZero.L 53022 505 214) (ReadZero.L 53026 415 53) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53022 505 214) (ReadZero.L 53168 288 67) (ReadZero.L 27132 504 471) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.
 - pose proof (proj1 (down (ReadZero.L 53049 510 905) (ReadZero.L 53047 508 250) (ReadZero.L 53048 419 1037) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53047 508 250) (ReadZero.L 53042 505 248) (ReadZero.L 53046 433 52) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53042 505 248) (ReadZero.L 53168 288 67) (ReadZero.L 27290 504 472) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.
 - pose proof (proj1 (down (ReadZero.L 53069 510 938) (ReadZero.L 53067 508 283) (ReadZero.L 53068 442 616) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53067 508 283) (ReadZero.L 53062 505 282) (ReadZero.L 53066 451 638) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53062 505 282) (ReadZero.L 53168 288 67) (ReadZero.L 27448 504 473) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.
Qed.
Definition bits l:=if flag st (id (grant l)) then 2^64-1 else 0.
Definition value_mask l:=Z.land (word st (id (picks l))) (bits l).
Lemma channel l : (l<3)%nat -> good d st 64 (op (granted l)) (value_mask l).
Proof.
 intro L0. pose proof (mask l L0) as T.
 assert (A:atwidth (picks l) 64 /\ atwidth (grant l) 1) by (do 3 (destruct l;[vm_compute;auto|]);lia).
 pose proof (ArbGate.expand d st (op (grant l)) _ (tap_bit _ _ H _ _ _ (proj2 A))) as Z0.
 pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) Z0 Z0) as Y.
 assert (Q:good d st 64 (Arb.double 32 (Arb.fill (op (grant l)))) (bits l)).
 { unfold bits. destruct (flag st (id (grant l)));split;try lia;exact Y. }
 exact (wiring _ _ H _ _ _ _ _ _ T ltac:(lia) (clear_bits d st 64 ltac:(lia) (op (picks l)) _ _ _
   (PhysicalPc.get _ _ H _ _ _ _ (proj1 A)) Q)).
Qed.
Lemma fired p i : StqStaStage.member_port p -> StqWrite.flag_of st (StqStaStage.advance p)=true -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports (StqFastTypeAmoCause.port p)) i ->
 Z.testbit (word st 27451) (Z.of_nat i)=true.
Proof.
 intros P E I R. set (l:=StqFastTypeAmoCause.port p) in *.
 assert (L0:(l<3)%nat) by exact (proj1 (StqFastTypeAmoCause.index _ P)).
 assert (A:drives (L 27450 508 249) 64 (VExprBinOp VBinBOr (op (granted 0%nat)) (op (granted 1%nat)))) by (vm_compute;reflexivity).
 assert (B:drives (L 27451 510 904) 64 (VExprBinOp VBinBOr (node 27450) (op (granted 2%nat)))) by (vm_compute;reflexivity).
 pose proof (wiring _ _ H _ _ _ _ _ _ A ltac:(lia)
    (set_bits _ _ 64 ltac:(lia) _ _ _ _ (channel 0%nat ltac:(lia)) (channel 1%nat ltac:(lia)))) as X.
 pose proof (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
    (set_bits _ _ 64 ltac:(lia) _ _ _ _ X (channel 2%nat ltac:(lia))))) as Y.
 pose proof (StqFastTypeQBWidthSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) (read_masks _ L0) R) as T.
 assert (U:Z.testbit (value_mask l) (Z.of_nat i)=true).
 { unfold value_mask,bits. rewrite (given _ P E : flag st (id (grant l))=true),Z.land_spec,(T : Z.testbit (word st (id (picks l))) (Z.of_nat i)=true),andb_true_l.
   change (Z.testbit (Z.ones 64) (Z.of_nat i)=true). apply Z.ones_spec_low;lia. }
 change (Z.testbit (word st (id (L 27451 510 904))) (Z.of_nat i)=true).
 rewrite Y,!Z.lor_spec,!orb_true_iff. do 3 (destruct l;[tauto|]);lia.
Qed.
End Rule.
End StqFastTypeQBSingleEmit.
