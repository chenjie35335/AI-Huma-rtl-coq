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
From Huma Require Import HumaDutWbRobGroup HumaDutStq HumaDutRobDoneTally HumaDutGprIqHistory HumaDutGprOpIq HumaDutGprLast HumaDutGprLastPath HumaDutExAlu
 HumaDutGprIqLayout HumaDutGprIqCount HumaDutGprIqGrant HumaDutGprIqCapacity HumaDutGprIqRequest HumaDutGprIqFire HumaDutGprIq HumaDutGprLastOp.
Module GprIqDispatch.
Import WbRobRetained GprOpIq GprIqLayout.
Definition placed st m i :=
 let p:=Z.to_nat (GprIqRank.rank st m) in
 pick st 1 (put i p)=1.
Definition route : packet_condition := fun s t m j k =>
 exists i l, GprIqHistory.bound s t j i /\ (l<6)%nat /\ k=arg l /\
   placed (fst(s(S t))) m i /\ pick (fst(s j)) 1 (take l i)=1.
Lemma select start env s k n t m :
 DutTrace.legal start env s k ->
 WbRobNonzero.allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m ->
 forall j a,route s t m j a -> GprIqGrant.route s t m j a.
Proof.
 intros L A D j a (i&l&B&L6&K&W&T).
 set (st:=fst (s (S t))). set (r:=GprIqRank.rank st m).
 assert (U:0<=r) by exact (proj1 (RobTally.range (GprIqRank.req st) m)).
 assert (P:(Z.to_nat r<7)%nat).
 { pose proof (proj1 (proj1 A)) as J. pose proof (proj1 (proj2 A)) as Act. pose proof (proj1 Act) as M.
   pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as C.
   destruct (Frame.at_edge _ _ _ _ C) as [d H].
   apply (GprIqCapacity.fits _ _ H _ Act).
   assert (Y:nth m [223086;223106;223127;223148;223169;223189;223209;223229] 0=Stq.id (GprIqRequest.fire m))
     by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite Y. exact (GprIqFire.fired _ _ _ _ _ _ _ L A D). }
 pose proof (GprIqFire.owned _ _ _ _ _ _ _ _ L A D P (eq_sym (Z2Nat.id _ U))) as O.
 exists i,(Z.to_nat r),l. exact (conj B (conj L6 (conj K (conj O (conj W T))))).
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
  refine (GprIqGrant.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  refine (conj A (conj T (conj M (ex_intro _ c (conj O _))))).
  intro Z. destruct (D Z) as [NZ Q]. split;[exact NZ|].
  intros t m Alloc p B W.
  pose proof (GprLastOp.ordinary _ _ _ _ _ _ _ L E Alloc (proj1 O)) as C.
  pose proof (select _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Alloc C) as Step.
  destruct (Q _ _ Alloc _ B W) as [G [Y U]].
  split;[exact G|]. split.
  - intros w l r F J X. exact (GprIq.lift _ _ _ _ _ _ _ _ (Step _) (Y _ _ _ F J X)).
  - intros j J Last. destruct (U j J Last) as [D0 D1]. split;[exact D0|].
    intros w l r F X. exact (GprIq.lift _ _ _ _ _ _ _ _ (Step _) (D1 _ _ _ F X)).
Qed.
End GprIqDispatch.
