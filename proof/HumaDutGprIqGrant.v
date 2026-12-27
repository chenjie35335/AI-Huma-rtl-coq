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
From Huma Require Import HumaDutGprIqHistory HumaDutGprOpIq HumaDutGprLast HumaDutGprLastPath HumaDutExAlu
 HumaDutGprIqLayout HumaDutGprIqOneHot HumaDutGprIqOrder HumaDutGprOpIqRoute HumaDutGprIq.
Module GprIqGrant.
Import WbRobRetained GprOpIq GprIqLayout.
Definition route : packet_condition := fun s t m j k =>
 exists i p l, GprIqHistory.bound s t j i /\ (l<6)%nat /\ k=arg l /\
   GprOpIqRoute.owns (fst(s (S t))) m p /\
   pick (fst(s(S t))) 1 (put i p)=1 /\ pick (fst(s j)) 1 (take l i)=1.
Lemma select start env s j t m k : DutTrace.legal start env s j ->
 route s t m j k -> GprIqHistory.route s t m j k.
Proof.
 intros L (i&p&l&B&L6&K&O&P&T).
 pose proof (proj1 B) as U. pose proof (proj1 (proj2 B)) as I.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 exists i,p,l. exact (conj B (conj L6 (conj K (conj O
   (conj (GprIqOrder.selected _ _ H _ _ I (proj1 O) P) (GprIqOneHot.selected _ _ _ _ J L6 I T)))))).
Qed.
Lemma weaken start env s k i (A B:packet_condition) :
 DutTrace.legal start env s k ->
 (forall j t m x, DutTrace.legal start env s j -> A s t m j x -> B s t m j x) ->
 dispatch A s k i -> dispatch B s k i.
Proof.
 intros L H [Z Q]. split;[exact Z|]. intros t m Alloc p W C.
 assert (Step: forall j, (j<k)%nat -> forall arg, A s t m (Nat.pred j) arg ->
      B s t m (Nat.pred j) arg).
 { intros j J arg. apply H. exact (prefix _ _ _ _ (Nat.pred j) L ltac:(lia)). }
 destruct (Q _ _ Alloc _ W C) as [G [Y U]].
 split;[exact G|]. split.
 - intros w l r F J X. exact (GprIq.lift _ _ _ _ _ _ _ _ (Step p ltac:(lia)) (Y _ _ _ F J X)).
 - intros j J Last. destruct (U j J Last) as [D0 D1]. split;[exact D0|].
   intros w l r F X. exact (GprIq.lift _ _ _ _ _ _ _ _ (Step j (proj1 Last)) (D1 _ _ _ F X)).
Qed.
Theorem on_trace start env s k n :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
  (67<=n<=70)%nat ->
  (Priority.event (env k) (env (S k)) prev i ->
    CsrIrq.arbitration prev st /\ LdEnable.trap prev=false /\ PhysicalChecker.matching prev st i /\
    exists c, ExAlu.encoding x c /\ (bitSlice x 7 12<>0 -> dispatch route s k i)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i x N P.
  refine (GprIq.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  refine (conj A (conj T (conj M (ex_intro _ c (conj O _))))).
  intro Z. exact (weaken start env s k i route GprIqHistory.route
    (DutEdge.previous _ _ _ _ L) (select start env s) (D Z)).
Qed.
End GprIqGrant.
