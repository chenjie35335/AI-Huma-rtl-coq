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
Module CsrPathMarkDecode.
Import WbRobMask GprPositivePins GprPositiveOp GprPositiveFields.
Local Notation db := (cache ps).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma address q r : atwidth q 43 -> code st q=115 ->
  drives_b db (amo r) 1 (test q 47)=true ->
  shape_b db (side1 r) 1=true -> shape_b db (side2 r) 1=true -> shape_b db (side3 r) 1=true ->
  pair db (first r) (amo r) (side3 r)=true -> pair db (high r) (first r) (side2 r)=true ->
  pair db (special r) (high r) (side1 r)=true -> drives (index r) 6 (sel r q) ->
  good d st 6 (op (index r)) (rd5 st q).
Proof.
  intros Q W A S T U X Y Z D.
  pose proof (opcode _ _ H _ Q _ _ A ltac:(lia)) as E.
  rewrite W in E.
  pose proof (pair_ok _ _ H _ _ _ _ _ X E (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ U))) as F.
  pose proof (pair_ok _ _ H _ _ _ _ _ Y F (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ T))) as G.
  pose proof (pair_ok _ _ H _ _ _ _ _ Z G (tap_bit d st H _ _ _ (GprPositiveMask.width _ _ _ S))) as R.
  apply (LoadLogic.mux d st H _ _ _ _ _ _ _ false 32 _ D ltac:(lia) R ltac:(split;[lia|reflexivity])).
  destruct (piece_value _ _ H _ Q 18 5 ltac:(lia) ltac:(lia) ltac:(lia)) as [V P].
  fold (rd5 st q) in V,P. split;[lia|].
  pose proof (join_value d st 1 5 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl P) as L.
  unfold parts in L. rewrite Zmod_0_l,Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ V) in L by lia. exact L.
Qed.
Lemma decode x r :
  GprPermitTree.checked (row_at cells) x ->
  drives (index r) 6 (sel r (queue x)) ->
  (exists j, member (bits x) j=true /\ B j true) -> field db x r=true ->
  code st (queue x)=115 -> fault st (queue x)=0 ->
  word st (id (addr r)) = rd5 st (queue x) /\
  word st (id (suppress r))=0 /\
  word st (id (permit x)) = Z.b2z (negb (rd5 st (queue x)=?0)).
Proof.
  intros (Q & _ & _ & T & K & J) D R A W F. unfold field in A. cbv zeta in A.
  rewrite !andb_true_iff in A.
  destruct A as [[[[[[[[[[[[V X] S1] S2] S3] C1] C2] C3] AD] NZ] U] SP] FP].
  pose proof (address _ _ Q W X S1 S2 S3 C1 C2 C3 D) as I.
  pose proof (proj2 (piece_value _ _ H _ Q 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as L.
  fold (fault st (queue x)) in L. rewrite F in L.
  pose proof (inv _ _ H _ _ false V L) as VAL.
  split;[exact (enabled _ _ H _ _ _ _ AD I VAL)|].
  destruct (GprPositiveMask.vector d st H _ _ FP) as (z & G & Z).
  rewrite <- (MatchFtqBus.same _ _ _ _ _ G) in Z.
  pose proof (GprPositiveBit.tap d st H _ _ 6 _ (fp_w _ FP) ltac:(lia) ltac:(lia) Z) as ZERO.
  pose proof (TrapLogic.band _ _ H _ _ _ _ _ false true (GprPositiveMask.extract _ _ _ _ SP) ZERO VAL) as NO.
  split;[unfold word;rewrite (proj2 (PhysicalGuard.field _ _ _ _ NO));reflexivity|].
  pose proof (union _ _ H _ _ _ _ U (nz_pin _ _ H _ _ _ NZ I) ZERO) as B0.
  destruct R as (j & M & Y).
  pose proof (GprPositiveBit.set _ _ H _ _ _ T M Y) as Z1.
  pose proof (GprPositiveBit.tap d st H _ _ 16 _ (GprPositiveBit.width _ _ T) ltac:(lia) ltac:(lia) Z1) as ONE.
  pose proof (TrapLogic.band _ _ H _ _ _ _ _ true _ K ONE B0) as MID.
  pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ true J MID VAL) as LAST.
  unfold word at 1. rewrite (proj2 (PhysicalGuard.field _ _ _ _ LAST)).
  destruct (rd5 _ _ =?0);reflexivity.
Qed.
End Circuit.
End CsrPathMarkDecode.
