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
From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScMask HumaDutStqFastTypeScEncoder
 HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow HumaDutStqFastTypeScShift.
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqSelector HumaDutNpcDeepLdIqFree
 HumaDutNpcDeepLdIqFreeMask HumaDutNpcDeepLdIqFreePrefix HumaDutNpcDeepLdIqStock
 HumaDutNpcDeepLdIqUnique HumaDutWbRobRetained HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Module NpcDeepLdIqPicker.
Import NpcDeepLdIqSelector NpcDeepLdIqFreeMask NpcDeepLdIqFreePrefix.
Lemma placed st i:(i<8)%nat ->
 port_id st i=word st (id (encoder i)) /\
 granted st (7-i)%nat=bitSlice (word st (id (pre i))) 63 (63+1).
Proof. intro I. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma winner i:(i<8)%nat -> granted st (7-i)%nat=1 ->
 let q:=port_id st i in 0<=q<64 /\ Z.testbit (request st i) q=true /\ chosen i st q=true.
Proof.
 intro I. destruct (placed st _ I) as [A B]. rewrite A,B. intros X. apply Z.eqb_eq in X.
 rewrite Reclaim.extract in X by lia. exact (scheduled _ _ H _ I X).
Qed.
Lemma remains i j q:(i<=j<8)%nat -> 0<=q<64 -> Z.testbit (request st j) q=true ->
 Z.testbit (request st i) q=true.
Proof.
 induction j as [|j IH];intros T Q A.
 - replace i with O by lia. exact A.
 - destruct (Nat.eq_dec i (S j)) as [->|N];[exact A|].
   rewrite (next _ _ H j q ltac:(lia) Q) in A.
   exact (IH ltac:(lia) Q (proj1 (andb_prop _ _ A))).
Qed.
Lemma unique i j q:(i<j<8)%nat -> 0<=q<64 -> chosen i st q=true ->
 Z.testbit (request st j) q=true -> False.
Proof.
 intros T Q A B. pose proof (remains (S i) j q ltac:(lia) Q B) as R.
 rewrite (next _ _ H i q ltac:(lia) Q),A,andb_false_r in R. discriminate.
Qed.
Local Opaque NpcDeepLdIqStock.pool.
Theorem picker : NpcDeepLdIqFree.picker st.
Proof.
 intros i I G. destruct (winner _ I G) as (Q&X&A). split.
 - pose proof (remains O i _ ltac:(lia) Q X) as S0. cbn [request] in S0.
   exact (NpcDeepLdIqStock.member _ _ H _ Q S0).
 - intros j J F E. destruct (winner _ J F) as (_&Y&B). rewrite <- E in Y,B.
   destruct (Nat.lt_trichotomy i j) as [T|[T|T]];[|exact T|];exfalso.
   + exact (unique i j _ ltac:(lia) Q A Y).
   + exact (unique j i _ ltac:(lia) Q B X).
Qed.
End Logic.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 NpcDeepLdIqUnique.isolated s j -> NpcDeepLdIqFree.local env s j.
Proof.
 intros L A. split;[|exact A]. intros u U.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 exact (picker _ _ H).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepLdIqUnique.isolated s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqFree.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqPicker.
