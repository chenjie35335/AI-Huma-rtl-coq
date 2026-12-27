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
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprIqHistory HumaDutGprOpIq HumaDutGprLast HumaDutGprLastPath HumaDutExAlu.
Module GprIq.
Import WbRobRetained GprOpIq.
Lemma lift prev st x y p o (A B:Z->Prop) : (forall k,A k->B k) ->
 launch A prev st x y p o -> launch B prev st x y p o.
Proof.
 intros F D. destruct D.
 - apply lane0;[unfold live in *;intuition auto|assumption].
 - apply lane1;[unfold live in *;intuition auto|assumption].
 - apply lane2;[unfold live in *;intuition auto|assumption].
 - apply lane3;[unfold live in *;intuition auto|assumption].
 - apply lane4;[unfold live in *;intuition auto].
 - apply lane5;[unfold live in *;intuition auto].
Qed.
Theorem on_trace start env s k n :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
  (67<=n<=70)%nat ->
  (Priority.event (env k) (env (S k)) prev i ->
    CsrIrq.arbitration prev st /\ LdEnable.trap prev=false /\ PhysicalChecker.matching prev st i /\
    exists c, ExAlu.encoding x c /\ (bitSlice x 7 12<>0 -> dispatch GprIqHistory.route s k i)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i x N P.
  refine (GprOpIq.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  refine (conj A (conj T (conj M (ex_intro _ c (conj O _))))).
  intro Z. destruct (D Z) as [NZ Q]. split;[exact NZ|].
  intros t m Alloc p B W.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
  pose proof (proj1 (RobPort.coordinates _ _ V I)) as R.
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (Frame.at_edge _ _ _ _ K) as [d H].
  change (Prf.preg (fst (s k)) (Slots.slot (env (S k)))<>0) in NZ.
  rewrite (slot_tag d _ _ H V I) in NZ.
  pose proof (GprIqHistory.running _ _ _ _ _ _ _ K R Alloc NZ) as Run.
  assert (Step: forall j, (j<k)%nat -> forall arg, GprIqHistory.route s t m (Nat.pred j) arg ->
      arrived s t m (Nat.pred j) arg).
  { intros j J arg G. exact (GprIqHistory.arrived start env s t m (Nat.pred j) arg (prefix _ _ _ _ (Nat.pred j) K ltac:(lia))
      (ltac:(intros q B0;apply Run;lia)) G). }
  destruct (Q _ _ Alloc _ B W) as [G [Y U]].
  split;[exact G|]. split.
  - intros w l r F J X. exact (lift _ _ _ _ _ _ _ _ (Step p ltac:(lia)) (Y _ _ _ F J X)).
  - intros j J Last. destruct (U j J Last) as [D0 D1]. split;[exact D0|].
    intros w l r F X. exact (lift _ _ _ _ _ _ _ _ (Step j (proj1 Last)) (D1 _ _ _ F X)).
Qed.
End GprIq.
