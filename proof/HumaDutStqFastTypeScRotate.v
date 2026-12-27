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
From Huma Require Import HumaDutExLoadMaskCore HumaDutStqFastTypeScBank HumaDutStqFastTypeScFirst HumaDutStqFastTypeScShift
 HumaDutStqFastTypeScGrant HumaDutSqCursor HumaDutStqArray.
Module StqFastTypeScRotate.
Import StqFastTypeScBank StqFastTypeScShift.
Definition pair := join 128 64 (ArbBus.expr bank) (ArbBus.expr bank).
Definition head st := word st 247224.
Lemma twice z x : 0<=x<128 -> Z.testbit (parts z z 64 64) x = Z.testbit z (x mod 64).
Proof.
 intro X. unfold parts. rewrite Z.lor_spec. destruct (Z_lt_ge_dec x 64).
 - rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low,(Z.mod_small x 64) by lia;reflexivity.
 - rewrite Z.shiftl_spec,Z.mod_pow2_bits_low,Z.mod_pow2_bits_high,orb_false_r by lia.
   assert (x mod 64 = x-64) by (symmetry;apply Z.mod_unique with 1;lia).
   congruence.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma add : target st=(word st 94861+head st) mod 64.
Proof.
 pose proof (SqCursor.add6 d st H (Stq.Pin 95459 403 360) (node 94861) (node 247224)
   _ _ ltac:(vm_compute;reflexivity)
   (proj2 (PhysicalPc.get d st H 94861 6 399 221 ltac:(vm_compute;auto)))
   (proj2 (PhysicalPc.get d st H 247224 6 856 714 ltac:(vm_compute;auto)))) as X.
 change (rd d st 95459=value 6 ((word st 94861+head st) mod 64)) in X.
 rewrite (proj1 (typed d st H 403 360 95459 6 ltac:(vm_compute;auto))) in X.
 unfold target,word at 1. rewrite X. reflexivity.
Qed.
Lemma rotate i : 0<=i<64 ->
 StqFastTypeScFirst.request st i=Z.testbit (ArbBus.val st bank) ((i+head st) mod 64).
Proof.
 intro I. pose proof (ArbBus.evaluate d st _ H valid) as V. rewrite width in V.
 pose proof (LoadAddress.combine d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) V V) as E.
 set (v:=ArbBus.val st bank) in *. set (p:=parts v v 64 64) in *.
 change (good d st 128 pair p) in E.
 destruct (PhysicalPc.get d st H 247224 6 856 714 ltac:(vm_compute;auto)) as [B T].
 fold (head st) in B,T. destruct E as [P W].
 assert (A:rd d st 94785=value 128 (Z.shiftr p (head st) mod 2^128)).
 { apply (compute d st H 94785 128 114 1079 (VExprBinOp VBinShr pair (node 247224))
     _ ltac:(vm_compute;reflexivity)).
   apply ExLoadMask.truncate;[lia|]. unfold ev. cbn [evalExpr]. unfold ev in W. rewrite W.
   unfold node. cbn [evalExpr]. unfold rd in T. rewrite T.
   change (value 128 (Z.shiftr (p mod 2^128) (head st mod 2^6))=value 128 (Z.shiftr p (head st))).
   now rewrite (Z.mod_small _ _ P),(Z.mod_small _ _ B). }
 rewrite (proj1 (typed d st H 114 1079 94785 128 ltac:(vm_compute;auto))) in A.
 unfold StqFastTypeScFirst.request,word at 1. rewrite A.
 change (Z.testbit (Z.shiftr p (head st) mod 2^128) i=Z.testbit v ((i+head st) mod 64)).
 rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. apply twice. lia.
Qed.
End Logic.
End StqFastTypeScRotate.
