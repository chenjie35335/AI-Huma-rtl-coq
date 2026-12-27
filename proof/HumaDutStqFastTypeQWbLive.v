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
From Huma Require Import HumaDutStqFastTypeQWbBank HumaDutStqFastTypeScFirst HumaDutStqFastTypeScShift
 HumaDutStqFastTypeScGrant HumaDutStqArray HumaDutStqFastTypeQWbRotate HumaDutMemReadyStore.
Module StqFastTypeQWbLive.
Import StqFastTypeQWbBank StqFastTypeScShift StqFastTypeQWbRotate.
Local Opaque bank routes.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma gate l k e b :
 atwidth k 1 -> ev d st e = value 1 (Z.b2z b) ->
 drives l 1 (both (op k) e) ->
 flag st (id l)=flag st (id k) && b.
Proof.
 intros T X D. pose proof (tap_bit d st H _ _ _ T) as Y.
 apply (ReadRoute.bit_value d st). apply (compute d st H _ _ _ _ _ _ D).
 unfold ev,both,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in X.
 unfold PhysicalGuard.read in Y. rewrite X,Y. destruct b,(flag st (id k));reflexivity.
Qed.
Lemma eligible i : (i<64)%nat ->
 Z.testbit (ArbBus.val st bank) (Z.of_nat i)=true -> MemReadyStore.live st (Z.of_nat i)=true /\ StqTrace.ff st (Z.of_nat i) 24 1=1.
Proof.
 intros I M. destruct (path _ I) as (A & B & C & D & F & t & R & O & K).
 pose proof (ArbBus.slice d st bank (Z.of_nat i) 1 _ H valid ltac:(lia) ltac:(lia)
   ltac:(rewrite width;lia) R) as U.
 rewrite <- Reclaim.extract in M by lia. unfold ArbBus.read,pick,StqWrite.cut in U.
 rewrite O,K in U. rewrite U in M. fold (flag st (id (final (line i)))) in M.
 pose proof (RobFlags.bit_at d st H (alive i)
    ltac:(split;[vm_compute;auto|cbn [alive offset size];lia])) as V.
 rewrite (gate _ _ _ _ (width_of _ _ _ D) V F),
   (gate _ _ (op (sc (line i))) (flag st (id (sc (line i)))) A (tap_bit d st H _ _ _ B) D),!andb_true_iff in M.
 destruct M as [[L _] X]. unfold flag in L. rewrite C in L. apply Z.eqb_eq in L.
 split;[|unfold StqTrace.ff;rewrite L;reflexivity].
 unfold MemReadyStore.live. replace (Z.shiftr (pick st 64 MemReadyStore.vec mod 2^64) (Z.of_nat i) mod 2^1)
   with (bitSlice (pick st 64 MemReadyStore.vec mod 2^64) (Z.of_nat i) (Z.of_nat i+1)).
 2:{ rewrite bitSlice_alt by lia. unfold bitSlice'. replace (Z.of_nat i+1-Z.of_nat i) with 1 by lia.
     rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
 rewrite Reclaim.extract,Z.mod_pow2_bits_low by lia.
 assert (Y:pick st 64 MemReadyStore.vec=bitSlice (word st 117591) 0 64) by reflexivity.
 rewrite Y. unfold bitSlice. rewrite Z.land_spec,Z.shiftr_spec by lia.
 change (Z.testbit (word st 117591) (Z.of_nat i+0) && Z.testbit (Z.ones 64) (Z.of_nat i)=true).
 rewrite Z.ones_spec_low,andb_true_r,Z.add_0_r by lia.
 rewrite <- Reclaim.extract by lia. exact X.
Qed.
End Logic.
End StqFastTypeQWbLive.
