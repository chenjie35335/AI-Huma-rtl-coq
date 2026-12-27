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
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert HumaDutStqFastTypeScEncoder HumaDutGprPermitPins.
From Huma Require Import HumaDutStqFastTypeQCutMask.
Module StqFastTypeQCutEncode.
Import StqFastTypeScMask StqFastTypeScEncoder StqFastTypeQCutMask.
Definition low := (Join (Zero 5) Probe).
Definition high := (Join (Zero 4) (Join Probe (Zero 1))).
Lemma seed_ok j : (j<1)%nat ->drives (bottom j) 6 (VExprBinOp VBinBOr (expr j low 1) (expr j high 2)).
Proof. intro J. do 1 (destruct j;[vm_compute;reflexivity|]);lia. Qed.
Section Logic.
Variable j:nat.
Hypothesis J:(j<1)%nat.
Variables d st:State.
Hypothesis H:observed d st.
Variable x:Z.
Hypothesis X:0<=x<64.
Hypothesis V:forall i,0<=i<64 -> chosen j st i=(i=?x).
Lemma forward ps i l : ok j i l ps -> 0<=i ->
 atwidth l 6 -> word st (id l)=running x i -> word st (id (encoder j))=x.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l T A W Y.
 - destruct T as [-> R]. rewrite R in Y. unfold running in Y.
   rewrite (proj2 (Z.ltb_lt x 64) ltac:(lia)) in Y. exact Y.
 - destruct T as [B [C [D U]]].
   apply (IH _ _ U ltac:(lia) (width_of _ _ _ D)).
   rewrite (merge _ _ H _ _ _ _ _ D (PhysicalPc.get d st H _ _ _ _ W) (piece j J _ _ H i p C ltac:(lia))).
   unfold mask. rewrite Y,V by lia. apply increment;lia.
Qed.
Theorem encoded : word st (id (encoder j))=x.
Proof.
 pose proof (seed_ok j J) as D.
 apply (forward _ _ _ (cert j J) ltac:(lia) (width_of _ _ _ D)).
 rewrite (merge _ _ H _ _ _ _ _ D
  (piece j J _ _ H 1 low ltac:(vm_compute;repeat constructor) ltac:(lia))
  (piece j J _ _ H 2 high ltac:(vm_compute;repeat constructor) ltac:(lia))).
 unfold mask. rewrite !V by lia.
 change (running x 3) with (running x (2+1)). rewrite <- (increment x 2 X ltac:(lia)). change (running x 2) with (running x (1+1)). rewrite <- (increment x 1 X ltac:(lia)).
 assert (U:running x 1=0).
 { unfold running. destruct (x<?1) eqn:T;[apply Z.ltb_lt in T;lia|reflexivity]. }
 now rewrite U,Z.lor_0_l.
Qed.
End Logic.
End StqFastTypeQCutEncode.
