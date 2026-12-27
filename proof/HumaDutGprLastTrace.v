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
From Huma Require Import HumaDutGprLast HumaDutGprLastAlu HumaDutExAlu HumaDutExAluGpr.
Module GprLastTrace.
Import GprLast GprLastAlu WbRobNonzero WbRobTransition WbRobRetained GprOrigin GprOriginMatch.
Definition data (s:nat->IFF) k i c :=
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
  a<>0 /\ (forall t m, allocated_lane s k n t m -> delivery s k n a t m) /\
  forall t m p j, allocated_lane s k n t m -> (S (S t)<=p<=j)%nat -> clears s p n ->
    last s a k j -> recorded_tag (fst (s j)) n=a ->
    selected (fst (s j)) a c (word st 215200) (word st 215215).
Lemma result_at start env s k i c :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  Priority.event (env k) (env (S k)) prev i ->
  CsrIrq.taken prev=false -> data s k i c ->
  ArbReplay.read s k i = ExAlu.result c (word st 215200) (word st 215215).
Proof.
  intros L prev st E R [NZ [D G]].
  destruct (final _ _ _ _ _ L E R NZ D) as (t & m & p & j & A & P & C & J & T & X).
  rewrite X. destruct (ExAluGpr.inputs _ _ _ _ (prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L)
    ltac:(pose proof (proj1 J);lia))) as (d & H & I).
  exact (GprLastAlu.value _ _ _ _ _ _ H I (proj1 (proj2 J)) (G t m p j A P C J T)).
Qed.
Lemma normal start env s k :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  Priority.event (env k) (env (S k)) prev i ->
  CsrIrq.arbitration prev st -> LdEnable.trap prev=false ->
  GprPositiveAddress.normal prev st i.
Proof.
  intros L prev st i E A T.
  split;[exact (StqFastTypeRetire.clean _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E T)|].
  apply orb_false_iff in T as [R S].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as B.
  split;[exact R|]. split;[|exact (RdStep.accepted _ _ _ H B A R S)].
  unfold ResultRd.trapped. rewrite (LdStep.irq d st H B),<- (proj1 A),<- (proj2 A R),R,S. reflexivity.
Qed.
Lemma legal x c : ExAlu.encoding x c -> GprPositiveLookup.encoding x.
Proof.
  intros [O [F G]]. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal.
  rewrite O,F,G. destruct c;cbn [ExAlu.code ExAlu.funct7];tauto.
Qed.
Theorem on_trace start env s k n :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  let x:=insn (source s k i) in
  (67<=n<=70)%nat ->
  (Priority.event (env k) (env (S k)) prev i ->
    CsrIrq.arbitration prev st /\ LdEnable.trap prev=false /\
    PhysicalChecker.matching prev st i /\
    exists c, ExAlu.encoding x c /\ (bitSlice x 7 12<>0 -> data s k i c)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i x N U. destruct (le_dec n 68) as [B|B].
  - refine (GprPositive.on_trace _ _ _ _ n L ltac:(lia) _).
    intros E R. destruct (U E) as (A & T & M & c & K & _).
    destruct (normal _ _ _ _ L E A T) as (F & _ & I & Q).
    exact (conj F (conj I (conj Q (conj M (legal _ _ K))))).
  - refine (ArbReplay.on_trace _ _ _ _ n L ltac:(lia) _).
    intros E R y Y. destruct (U E) as (A & T & M & c & K & D).
    pose proof (normal _ _ _ _ L E A T) as F.
    pose proof (proj2 (GprPositive.address _ _ _ _ L E M F (legal _ _ K))) as W.
    assert (NZ:source s k i<>0).
    { intro Z. pose proof (proj1 K) as O. unfold x in O. rewrite Z in O. discriminate. }
    pose proof (proj1 (GprOriginCommit.matching _ _ _ _ L E (or_introl NZ))
      M (or_intror (proj2 (proj2 (proj2 F))))) as X.
    fold i prev x in X,W,R,Y. fold st in R,Y,W.
    rewrite W,<- X in R. rewrite <- X in Y.
    destruct (Frame.at_edge _ _ _ _ L) as [d H].
    rewrite (ExAlu.write d st _ _ _ H K) in Y. injection Y as Y.
    rewrite <- Y. exact (result_at _ _ _ _ _ _ L E (proj1 (proj2 F)) (D R)).
Qed.
End GprLastTrace.
