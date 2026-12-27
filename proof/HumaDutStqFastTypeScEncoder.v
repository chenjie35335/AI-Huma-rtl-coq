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
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert.
Module StqFastTypeScEncoder.
Import StqFastTypeScMask StqFastTypeScCert.
Definition running x i := if x <? i then x else 0.
Lemma increment x i : 0<=x<64 -> 0<=i<64 ->
 Z.lor (running x i) (if i=?x then i else 0)=running x (i+1).
Proof.
 intros X I. unfold running. destruct (i=?x) eqn:E.
 - apply Z.eqb_eq in E. subst i. rewrite Z.ltb_irrefl,Z.lor_0_l. rewrite (proj2 (Z.ltb_lt x (x+1)) ltac:(lia)). reflexivity.
 - apply Z.eqb_neq in E. rewrite Z.lor_0_r.
   destruct (x<?i) eqn:A;destruct (x<?i+1) eqn:B;try reflexivity;
     first [apply Z.ltb_lt in A|apply Z.ltb_ge in A];first [apply Z.ltb_lt in B|apply Z.ltb_ge in B];lia.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Variable x:Z.
Hypothesis X:0<=x<64.
Hypothesis V:forall i,0<=i<64 -> chosen st i=(i=?x).
Lemma forward ps i l : ok i l ps -> 0<=i ->
 atwidth l 6 -> word st (id l)=running x i -> word st 94861=x.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l T A W Y.
 - destruct T as [-> R]. rewrite R in Y. unfold running in Y.
   rewrite (proj2 (Z.ltb_lt x 64) ltac:(lia)) in Y. exact Y.
 - destruct T as [B [C [D U]]].
   apply (IH _ _ U ltac:(lia) (width_of _ _ _ D)).
   rewrite (merge _ _ H _ _ _ _ _ D (PhysicalPc.get d st H _ _ _ _ W) (piece _ _ H i p C ltac:(lia))).
   unfold mask. rewrite Y,V by lia. apply increment;lia.
Qed.
Definition low := (Join (Zero 5) Probe).
Definition high := (Join (Zero 4) (Join Probe (Zero 1))).
Theorem encoded : word st 94861=x.
Proof.
 assert (D:drives seed 6 (VExprBinOp VBinBOr (expr low 1) (expr high 2))) by (vm_compute;reflexivity).
 apply (forward _ _ _ cert ltac:(lia) (width_of _ _ _ D)).
 rewrite (merge _ _ H _ _ _ _ _ D
  (piece _ _ H 1 low ltac:(vm_compute;repeat constructor) ltac:(lia))
  (piece _ _ H 2 high ltac:(vm_compute;repeat constructor) ltac:(lia))).
 unfold mask. rewrite !V by lia.
 change (running x 3) with (running x (2+1)). rewrite <- (increment x 2 X ltac:(lia)). change (running x 2) with (running x (1+1)). rewrite <- (increment x 1 X ltac:(lia)).
 assert (U:running x 1=0).
 { unfold running. destruct (x<?1) eqn:T;[apply Z.ltb_lt in T;lia|reflexivity]. }
 now rewrite U,Z.lor_0_l.
Qed.
End Logic.
End StqFastTypeScEncoder.
