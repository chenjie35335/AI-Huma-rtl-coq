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
From Huma Require Import HumaDutStqFastTypeScBank HumaDutStqFastTypeScFirst HumaDutStqFastTypeScShift
 HumaDutStqFastTypeScGrant HumaDutStqArray HumaDutStqFastTypeScRotate.
From Huma Require Import HumaDutStqFastTypeScFire HumaDutStqFastTypeQVector HumaDutStqFastTypeQValid
 HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQWbPort HumaDutStqFastTypeQWbBank HumaDutSqNextWb.
Module NpcDeepStaTlbGo.
Import StqFastTypeScBank StqFastTypeScShift StqFastTypeScRotate StqFastTypeQPendingTools.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma equal i:(i<64)%nat -> id (wbp (line i))=StqArray.base (Z.of_nat i)+24.
Proof.
 intro I. pose proof (proj1 (proj2 (proj2 (StqFastTypeQWbBank.path _ I)))) as T.
 assert (W:id (wbp (line i))=id (StqFastTypeQWbBank.wbp (StqFastTypeQWbBank.line i))).
 { do 64 (destruct i;[reflexivity|]);lia. }
 exact (eq_trans W T).
Qed.
Lemma eligible i : (i<64)%nat ->
 Z.testbit (ArbBus.val st bank) (Z.of_nat i)=true -> pending st (Z.of_nat i)=true.
Proof.
 intros I M. destruct (path _ I) as (A & B & C & D & F & t & R & O & K).
 pose proof (ArbBus.slice d st bank (Z.of_nat i) 1 _ H valid ltac:(lia) ltac:(lia)
   ltac:(rewrite width;lia) R) as U.
 rewrite <- Reclaim.extract in M by lia. unfold ArbBus.read,pick,StqWrite.cut in U.
 rewrite O,K in U. rewrite U in M. fold (flag st (id (final (line i)))) in M.
 pose proof (RobFlags.bit_at d st H (alive i)
    ltac:(split;[vm_compute;auto|cbn [alive offset size];lia])) as V.
 rewrite (StqFastTypeScFire.gate _ _ H _ _ _ _ (width_of _ _ _ D) V F),
   (StqFastTypeScFire.gate _ _ H _ _ (op (sc (line i))) (flag st (id (sc (line i)))) A (tap_bit d st H _ _ _ B) D),!andb_true_iff in M.
 destruct M as [[L _] _]. unfold flag in L. rewrite (equal _ I) in L. apply Z.eqb_eq in L.
 unfold pending,StqTrace.ff. rewrite L. reflexivity.
Qed.
Lemma winner q : 0<=q<64 -> ready st=true -> target st=q -> pending st q=true.
Proof.
 intros Q A T. destruct (StqFastTypeScFirst.scheduled d st H A) as [I M].
 rewrite (rotate _ _ H _ I),<-(add d st H),T in M.
 rewrite <- (Z2Nat.id q ltac:(lia)) in M |- *. apply eligible;[lia|exact M].
Qed.

Lemma shift_eq a q:0<=q<64 -> Z.testbit (Z.shiftl 1 a) q=true -> a=q.
Proof.
 intros Q B. rewrite Z.shiftl_spec in B by lia. change (Z.testbit (2^0) (q-a)=true) in B. rewrite Z.pow2_bits_eqb in B by lia.
 apply Z.eqb_eq in B;lia.
Qed.
Lemma fire i v q:(i<3)%nat -> 0<=q<64 ->
 Z.testbit (StqFastTypeQVector.addbit st i v) q=true -> Z.testbit v q=true \/ pending st q=true.
Proof.
 intros I Q. unfold StqFastTypeQVector.addbit. destruct (StqFastTypeQValid.ready st i) eqn:E;[|auto].
 rewrite Z.lor_spec,orb_true_iff. intros [V|V];[now left|right].
 rewrite <- (shift_eq _ _ Q V). unfold pending. rewrite (proj2 (StqFastTypeQWbPort.selected _ _ H _ I E)). reflexivity.
Qed.
Theorem notified q:0<=q<64 -> SqNextWb.completed st q=true -> pending st q=true.
Proof.
 intros Q. change ((bitSlice (word st 282477) q (q+1)=?1)=true -> pending st q=true).
 rewrite Reclaim.extract,(StqFastTypeQVector.go _ _ H) by lia.
 unfold StqFastTypeQVector.vector.
 assert (K:Z.testbit (StqFastTypeQVector.collected st) q=true -> pending st q=true).
 { intro X. destruct (fire 2%nat _ _ ltac:(lia) Q X) as [Y|Y];[|exact Y].
   destruct (fire 1%nat _ _ ltac:(lia) Q Y) as [Z|Z];[|exact Z].
   destruct (fire 0%nat 0 _ ltac:(lia) Q Z) as [A|A];[rewrite Z.bits_0 in A;discriminate|exact A]. }
 destruct (flag st 95458) eqn:F;[|exact K]. rewrite Z.lor_spec,orb_true_iff.
 intros [X|X];[exact (K X)|exact (winner q Q F (shift_eq _ _ Q X))].
Qed.
End Logic.
End NpcDeepStaTlbGo.
