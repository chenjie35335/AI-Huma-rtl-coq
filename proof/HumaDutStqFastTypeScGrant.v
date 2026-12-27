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
 HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeScShift.
Module StqFastTypeScGrant.
Import StqFastTypeScShift.
Definition extra := assignment 367740 64 (RV.lit 1 0).
Lemma extra_pin : row_at inputs 2 867 = Some extra.
Proof. vm_compute;reflexivity. Qed.
Lemma matched (a b:bool) (x y q:Z) : 0<=q<64 ->
 Z.testbit (if a then (if a then (if b then 0 else Z.shiftl 1 x) else y) else 0) q=true ->
 a=true /\ x=q.
Proof.
 intros Q T. destruct a;[|rewrite Z.bits_0 in T;discriminate].
 destruct b;[rewrite Z.bits_0 in T;discriminate|]. split;[reflexivity|].
 rewrite Z.shiftl_spec in T by lia. destruct (q-x) eqn:E;[lia|destruct p;discriminate|discriminate].
Qed.
Theorem grant start env s j q :
 DutTrace.legal start env s j -> 0<=q<64 ->
 let st:=fst (s j) in SqNextControl.resolve st q=true ->
 ready st=true /\ target st=q.
Proof.
 intros L Q st V. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
 destruct (B _ _ _ extra_pin) as [y [Y Z]].
 assert (G:good d st 64 (node 367740) y) by exact (conj Y (eq_trans (A _ _ _ extra_pin) Z)).
 pose proof (tap_bit d st H 95458 156 153 ltac:(vm_compute;auto)) as T.
 assert (D : drives (ReadZero.L 282473 418 798) 64 (VExprCond (tap_expr 1 bad) (RV.lit 64 0) (node 95720))) by (vm_compute;reflexivity).
 pose proof (RobFlags.bit_at d st H bad ltac:(split;[vm_compute;auto|cbn;lia])) as F.
 assert (M:good d st 64 (node 282473) (if pick st 1 bad=?1 then 0 else word st 95720)).
 { split;[destruct (_=?_);[lia|exact (proj1 (PhysicalPc.get d st H 95720 64 406 645 ltac:(vm_compute;auto)))]|].
   apply (compute d st H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (_=?_);[lia|exact (proj1 (PhysicalPc.get d st H 95720 64 406 645 ltac:(vm_compute;auto)))]|].
   generalize F. generalize (tap_expr 1 bad). intros c C. unfold ev. cbn [evalExpr]. unfold ev in C. rewrite C.
   pose proof (proj2 (PhysicalPc.get d st H 95720 64 406 645 ltac:(vm_compute;auto))) as X.
   unfold rd,node in *. cbn [evalExpr]. rewrite X. destruct (_=?_);reflexivity. }
 pose proof (LoadLogic.mux d st H 282474 420 660 64 95458 (node 282473) (node 367740) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) T M G) as N.
 pose proof (LoadLogic.mux d st H 282476 427 697 64 95458 (node 282474) (RV.lit 64 0) _ _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) T N ltac:(split;[lia|reflexivity])) as P.
 change ((bitSlice (word st 282476) q (q+1)=?1)=true) in V.
 rewrite Reclaim.extract,(MatchFtqBus.same _ _ _ _ _ P) in V by lia.
 rewrite (shifted d st H) in V.
 exact (matched (flag st 95458) (pick st 1 bad =?1) (target st) y q Q V).
Qed.
End StqFastTypeScGrant.
