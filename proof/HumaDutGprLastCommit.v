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
From Huma Require Import HumaDutGprLast HumaDutGprLastIssue HumaDutGprLastAlu HumaDutGprLastTrace
 HumaDutGprLastPath HumaDutExAlu.
Module GprLastCommit.
Import WbRob WbRobNonzero WbRobRetained WbRobTransition GprLastIssue GprLastPath.
Definition issue (s:nat->IFF) k j t m c w r :=
  let st:=fst (s (S k)) in
  launch (fst (s (Nat.pred j))) (fst (s j)) c (WbRobOwned.rename s t m)
    (word st 215200) (word st 215215) (id (packet w)) (id (ArbExec.result r)).
(* Only constrain the issue packet feeding an observed completion or
   a final source for the retired tag. Other tags and cycles are free. *)
Definition dispatch (s:nat->IFF) k i c :=
  let prev:=fst (s k) in let n:=RobPhysical.index prev i in let a:=Prf.preg prev i in
  a<>0 /\ forall t m, allocated_lane s k n t m ->
  WbRobOrdinary.ordinary s t m /\
  forall p, (S (S t)<=p<k)%nat -> clears s p n ->
  let st:=fst (s p) in
  (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
  (forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      issue s k p t m c w r) /\
  forall j, (p<=j)%nat -> GprLast.last s a k j ->
    let next:=fst (s j) in
    lsu next a /\ forall w l r, In (w,(l,r)) mapping -> ArbResults.hit next a l r=true ->
      issue s k j t m c w r.
Lemma reduce start env s k i c :
  DutTrace.legal start env s (S k) ->
  Priority.event (env k) (env (S k)) (fst (s k)) i ->
  dispatch s k i c -> GprLastTrace.data s k i c.
Proof.
  intros L E [NZ Q]. pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
  pose proof (proj1 (RobPort.coordinates _ _ V I)) as N.
  set (prev:=fst (s k)) in *. set (n:=RobPhysical.index prev i) in *.
  change (n<128)%nat in N.
  destruct (allocated_tag _ _ _ _ _ L E NZ) as (u & v & Alloc & U & Tag & Tags).
  fold prev n in Tag,Tags.
  assert (Z:recorded_tag prev n<>0).
  { unfold prev. rewrite (Tags k ltac:(pose proof (proj1 (proj1 Alloc));lia)),<-Tag. exact NZ. }
  split;[exact NZ|]. split.
  - intros t m A. destruct (U _ _ A) as [-> ->].
    destruct (Q _ _ A) as [Ord D].
    split;[exact (WbRobOrdinary.mask _ _ _ _ _ _ _ K A Ord)|].
    intros p P C. destruct (D _ P C) as [G [Y _]]. split;[exact G|].
    intros w l r M B R.
    destruct (path _ _ _ _ _ _ _ _ _ _ _ _ _ _ K N Z A P (Y w l r M B R)) as (X & W & T & _).
    exact (conj X (conj W (eq_trans T (eq_sym Tag)))).
  - intros t m p j A P C J T.
    pose proof (proj1 J) as B.
    destruct (proj2 (proj2 (proj2 (Q _ _ A) p ltac:(lia) C)) j (proj2 P) J) as [F W].
    intros l r M H. destruct (integer_route _ _ _ _ F M H) as [w D].
    destruct (path _ _ _ _ _ _ _ j _ _ _ _ _ _ K N Z A ltac:(lia) (W w l r D H)) as (_ & _ & _ & Y).
    exact Y.
Qed.
Theorem on_trace start env s k n :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
  let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
  (67<=n<=70)%nat ->
  (Priority.event (env k) (env (S k)) prev i ->
    CsrIrq.arbitration prev st /\ LdEnable.trap prev=false /\ PhysicalChecker.matching prev st i /\
    exists c, ExAlu.encoding x c /\ (bitSlice x 7 12<>0 -> dispatch s k i c)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i x N P.
  refine (GprLastTrace.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  exact (conj A (conj T (conj M (ex_intro _ c (conj O (fun Z=>reduce _ _ _ _ _ _ L E (D Z))))))).
Qed.
End GprLastCommit.
