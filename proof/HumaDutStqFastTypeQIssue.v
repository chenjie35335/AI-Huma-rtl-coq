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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQSend HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQCursor HumaDutLdOwnerClass HumaDutRobDoneOffers HumaDutStqFastTypeQDecoded HumaDutStqFastTypeQAddress HumaDutStqFastTypeQCompact HumaDutStqFastTypeAmoCause HumaDutStqFastTypeLink HumaDutStqFastTypeReplay HumaDutWbRobIngress HumaDutRobDoneEnqueue.
Module StqFastTypeQIssue.
Import StqFastTypeQSend StqFastTypeQRank StqFastTypeQDecoded StqFastTypeQOrigin StqFastTypeQLink.
Definition amo i:=nth i [(Pin 219858 2 399);(Pin 219899 2 614);(Pin 219940 2 835);(Pin 219981 2 1062);(Pin 220022 2 1295);(Pin 220062 3 134);(Pin 220103 3 379);(Pin 220144 3 627)] (Pin 0 0 0).
Definition notlr i:=nth i [(Pin 219867 2 432);(Pin 219908 2 647);(Pin 219949 2 868);(Pin 219990 2 1095);(Pin 220030 2 1328);(Pin 220071 3 167);(Pin 220112 3 412);(Pin 220153 3 659)] (Pin 0 0 0).
Lemma checked i : (i<8)%nat ->
 drives (amo i) 1 (VExprBinOp VBinEq (ref (kindpin i)) (RV.lit 5 18)) /\
 drives (atomic i) 1 (VExprBinOp VBinLAnd (ref (amo i)) (ref (notlr i))) /\ at_pin (notlr i) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma classify d st i : observed d st -> (i<8)%nat -> flag_of st (store i)=true ->
 (kind st i=6 \/ kind st i=18) /\ PhysicalGuard.read d st (id (mode i)) true.
Proof.
 intros H I V. destruct (StqFastTypeQDecoded.checked i I) as (T&U&W&E&R&M&_).
 destruct (checked i I) as [A [B C]].
 pose proof (LdOwnerClass.eq5 d st H _ _ 6 T ltac:(lia) E) as X.
 pose proof (LdOwnerClass.eq5 d st H _ _ 18 T ltac:(lia) A) as Y.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ B Y (flagbit _ _ H _ C)) as Z0.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ R X Z0) as Z1.
 split.
 - unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ Z1),orb_true_iff,andb_true_iff,!Z.eqb_eq in V.
   rewrite (proj1 (links _ _ I)). tauto.
 - destruct (StqFastTypeQSend.checked i I) as (_&_&_&_&_&_&_&_&_&_&_&S&_). pose proof (flagbit _ _ H _ S) as D.
   rewrite V in D.
   pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ M (flagbit _ _ H _ W) D) as Z2.
   now rewrite orb_true_r in Z2.
Qed.
Definition index st i := (StqFastTypeQCursor.start st + rank st i) mod 64.
Lemma issue d st n i : observed d st -> (i<8)%nat -> StqFastTypeAmoCause.dispatched st n i ->
 RobEnqueue.active st i /\ req st i=true /\ (kind st i=6 \/ kind st i=18) /\
 lane st i=index st i /\ SqNextControl.fresh st (lane st i)=true.
Proof.
 intros H I D. destruct (StqFastTypeQCompact.dispatch _ _ H n i I D) as [A [W R]].
 destruct (classify _ _ _ H I W) as [K M].
 pose proof (StqFastTypeQAddress.location d st H i I M) as Y.
 split;[exact A|]. split;[exact R|]. split;[exact K|]. split;[exact Y|].
 rewrite Y. exact (StqFastTypeQCursor.assigned _ _ H _ (StqFastTypeQGrant.enough _ _ H i A R)).
Qed.
Lemma rename start env s t i :
 DutTrace.legal start env s (S t) -> (i<8)%nat ->
 kind (fst (s (S t))) i = StqFastTypeLink.kind (word (fst (s t)) (MatchDecodeBus.in_key i)).
Proof.
 intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
 assert (T:In (WbRobIngress.lane i) MatchDispatch.dispatch) by (apply nth_In;exact I).
 pose proof (Capture.capture _ _ _ G U _ _ _ (proj1 (Forall_forall _ _) SqNextDispatch.ff _ T)) as Z0.
 do 8 (destruct i;[exact Z0|]);lia.
Qed.
Lemma opcode start env s t i :
 DutTrace.legal start env s (S t) -> (i<8)%nat ->
 kind (fst (s (S t))) i=6 -> StqFastTypeAmoCause.opcode s t i=35.
Proof.
 intros L I K. rewrite (rename _ _ _ _ _ L I) in K.
 pose proof (proj1 (StqFastTypeReplay.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I)) as X.
 rewrite K,Z.eqb_refl in X. exact (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ (eq_sym X)))).
Qed.
End StqFastTypeQIssue.
