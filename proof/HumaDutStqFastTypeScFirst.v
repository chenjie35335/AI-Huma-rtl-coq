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
Module StqFastTypeScFirst.
Import StqFastTypeScMask StqFastTypeScPrefix StqFastTypeScGrow StqFastTypeScShift ExLoadBits.
Definition pre:=ReadZero.L 94793 133 466.
Definition neg:=ReadZero.L 94794 156 152.
Definition request st i:=Z.testbit (word st 94785) i.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma picked i : 0<=i<64 ->
 chosen st i = Z.testbit (single (word st 94785) (word st 94793)) i.
Proof.
 intro I.
 pose proof (rising d st H pre 64 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as U.
 pose proof (least d st H raw 128 64 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as T.
 assert (D:drives neg 64 (invert (RV.resize 64 (up pre 64 1)))) by (vm_compute;reflexivity).
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st _ _ _ U))) as A.
 pose proof (drive d st H neg 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H neg 64 _ (width_of _ _ _ D) B) as C.
 assert (M:drives selected 64 (both (low raw 128 64) (op neg))) by (vm_compute;reflexivity).
 pose proof (drive d st H selected 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (from_good d st _ _ _ T) C) i I) as F.
 unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec by lia. exact F.
Qed.
Lemma active : ready st=true -> Z.testbit (word st 94793) 63=true.
Proof.
 pose proof (RobFlags.bit_at d st H (t pre 64 63) ltac:(split;[vm_compute;auto|cbn;lia])) as A.
 pose proof (RobFlags.bit_at d st H (Tap 95096 4 (Some 3) 115 169) ltac:(split;[vm_compute;auto|cbn;lia])) as B.
 assert (D:drives (ReadZero.L 95458 156 153) 1 (VExprBinOp VBinLAnd (tap_expr 1 (t pre 64 63))
   (tap_expr 1 (Tap 95096 4 (Some 3) 115 169)))) by (vm_compute;reflexivity).
 assert (G: PhysicalGuard.read d st 95458
   ((pick st 1 (t pre 64 63)=?1) && (pick st 1 (Tap 95096 4 (Some 3) 115 169)=?1))).
 { apply (compute d st H _ _ _ _ _ _ D).
   generalize A B. generalize (tap_expr 1 (t pre 64 63)) (tap_expr 1 (Tap 95096 4 (Some 3) 115 169)).
   clear A B. intros a b A B. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in A,B. rewrite A,B. destruct (_=?1),(_=?1);reflexivity. }
 unfold ready. rewrite (ReadRoute.bit_value _ _ _ _ G),andb_true_iff.
 intros [T _]. rewrite <- Reclaim.extract by lia. exact T.
Qed.
Theorem scheduled : ready st=true -> 0<=word st 94861<64 /\ request st (word st 94861)=true.
Proof.
 intro R. destruct (earliest _ _ (prefix _ _ H) (active R)) as [x [X [W P]]].
 rewrite (StqFastTypeScEncoder.encoded _ _ H x X
   (fun i I=>eq_trans (picked i I) (P i I))). auto.
Qed.
End Logic.
End StqFastTypeScFirst.
