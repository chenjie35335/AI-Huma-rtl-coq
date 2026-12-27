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
From Huma Require Import HumaDutGprLastCommit HumaDutGprLastNormal HumaDutGprLastElimTrace.
Module GprLastOp.
Import WbRob WbRobNonzero WbRobRetained WbRobTransition GprLastCommit GprLastPath.
(* The architectural instruction and the rename tag must come from
   the same ROB allocation. A reset would have left a zero packet. *)
Lemma allocated start env s k n t m :
  DutTrace.legal start env s k -> (n<128)%nat -> allocated_lane s k n t m ->
  GprOrigin.replay s k n <> 0 ->
  GprOrigin.replay s k n = WbRobOrdinary.packet s t m.
Proof.
  intros L N [[T [_ U]] I].
  induction k as [|k IH];[lia|].
  intro NZ. destruct k as [|k];[lia|]. cbn [GprOrigin.replay] in NZ |- *.
  destruct (flag _ _) eqn:R;[|contradiction].
  destruct (Nat.eq_dec t k) as [->|D].
  - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    destruct (WbRobEnqueue.selected _ _ _ _ H N I) as [A C].
    unfold GprOrigin.packet_at. rewrite A,C. reflexivity.
  - rewrite (U (S k) ltac:(lia)) in NZ |- *.
    exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) (fun j B=>U j ltac:(lia)) NZ).
Qed.
Lemma ordinary start env s k i t m :
  DutTrace.legal start env s (S k) ->
  Priority.event (env k) (env (S k)) (fst (s k)) i ->
  allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
  GprOriginMatch.insn (GprOrigin.source s k i) mod 128=51 ->
  WbRobOrdinary.ordinary s t m.
Proof.
  intros L E A O.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  assert (NZ:GprOrigin.source s k i<>0) by (intro X;rewrite X in O;discriminate).
  unfold GprOrigin.source in O. rewrite (allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ K (proj1 (RobPort.coordinates _ _ V I)) A NZ) in O.
  destruct A as [[T _] [[M _] _]].
  pose proof (prefix _ _ _ _ t K ltac:(lia)) as D.
  exact (conj (GprLastNormal.uniform _ (GprLastNormal.sent _ _ _ _ _ D M) O)
    (GprLastElimTrace.sent _ _ _ _ _ D M O)).
Qed.
Definition dispatch (s:nat->IFF) k i c :=
  let prev:=fst (s k) in let n:=RobPhysical.index prev i in let a:=Prf.preg prev i in
  a<>0 /\ forall t m, allocated_lane s k n t m ->
  forall p, (S (S t)<=p<k)%nat -> clears s p n ->
  let st:=fst (s p) in
  (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
  (forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      issue s k p t m c w r) /\
  forall j, (p<=j)%nat -> GprLast.last s a k j ->
    let next:=fst (s j) in
    lsu next a /\ forall w l r, In (w,(l,r)) mapping -> ArbResults.hit next a l r=true ->
      issue s k j t m c w r.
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
  refine (GprLastCommit.on_trace _ _ _ _ _ L N _). intro E.
  destruct (P E) as (A & T & M & c & O & D).
  refine (conj A (conj T (conj M (ex_intro _ c (conj O _))))).
  intro Z. destruct (D Z) as [NZ Q]. split;[exact NZ|].
  intros t m Alloc. exact (conj (ordinary _ _ _ _ _ _ _ L E Alloc (proj1 O)) (Q t m Alloc)).
Qed.
End GprLastOp.
