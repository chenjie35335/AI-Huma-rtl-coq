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
Module GprLast.
Import WbRob WbRobRetained WbRobNonzero WbRobExecution WbRobTransition ArbResults.
Local Opaque ArbResults.results.
Definition last (s:nat->IFF) a k j :=
  (j<k)%nat /\ results (fst (s j)) a <> [] /\
  forall h, (j<h<k)%nat -> results (fst (s h)) a=[].
Lemma latest s a k p :
  (p<k)%nat -> results (fst (s p)) a <> [] ->
  (forall h, (p<h<=k)%nat -> flag (fst (s h)) PhysicalGuard.running=true) ->
  exists j, (p<=j)%nat /\ last s a k j /\
    ArbReplay.replay s a k=fold_right Z.lor 0 (results (fst (s j)) a).
Proof.
  induction k as [|k IH];intros K F R;[lia|].
  cbn [ArbReplay.replay]. unfold ArbReplay.advance. setoid_rewrite (R (S k) ltac:(lia)).
  destruct (results (fst (s k)) a) as [|v vs] eqn:E.
  - assert (P:(p<k)%nat) by (destruct (Nat.eq_dec p k) as [->|];[contradiction|lia]).
    destruct (IH P F (fun h H=>R h ltac:(lia))) as (j & J & [B [D Q]] & Z).
    exists j. split;[exact J|]. split;[|setoid_rewrite E;exact Z]. split;[lia|]. split;[exact D|].
    intros h H. destruct (Nat.eq_dec h k) as [->|];[exact E|apply Q;lia].
  - exists k. split;[lia|]. split;[|now setoid_rewrite E].
    split;[lia|]. split;[setoid_rewrite E;discriminate|intros;lia].
Qed.
Lemma included w l r : In (w,(l,r)) mapping ->
  In (l,r) (List.combine ArbIssue.lanes ArbExec.routes).
Proof.
  intro M. assert (A:map snd mapping=skipn 4 (List.combine ArbIssue.lanes ArbExec.routes)) by reflexivity.
  rewrite <- (firstn_skipn 4 (List.combine ArbIssue.lanes ArbExec.routes)).
  apply in_or_app. right. rewrite <- A. exact (in_map snd _ _ M).
Qed.
Lemma trigger d st n a :
  observed d st -> WbRobFall.int_hit st n ->
  (forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
    WbRobPacket.allowed st w=true /\ WbRobPacket.writes st w=true /\ regtag st w=a) ->
  results st a<>[].
Proof.
  intros H (w & l & r & M & B & R) C.
  destruct (C _ _ _ M B R) as [A [W T]].
  assert (Hit:hit st a l r=true).
  { rewrite (WbRobPacket.route _ _ _ _ _ _ H M). unfold WbRobPacket.sent. now rewrite A,B,W,T,Z.eqb_refl. }
  pose proof (ExDivRoute.choose _ _ _ _ _ _ (included _ _ _ M) Hit) as I.
  change (In (ArbInteger.result st r) (results st a)) in I. intro D. rewrite D in I. contradiction.
Qed.
(* Only the edge that clears the integer pending bit needs a live tag.
   It establishes that there has been a physical write, even when another
   write to this tag supersedes it before retirement. *)
Definition delivery (s:nat->IFF) k n a t m :=
  expects s t m /\
  forall j, (S (S t)<=j<k)%nat -> clears s j n ->
    let st:=fst (s j) in
    (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
    forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      WbRobPacket.allowed st w=true /\ WbRobPacket.writes st w=true /\ regtag st w=a.
Theorem final start env s k i :
  DutTrace.legal start env s (S k) ->
  let st:=fst (s k) in let n:=RobPhysical.index st i in let a:=Prf.preg st i in
  Priority.event (env k) (env (S k)) st i -> CsrIrq.taken st=false -> a<>0 ->
  (forall t m, allocated_lane s k n t m -> delivery s k n a t m) ->
  exists t m p j, allocated_lane s k n t m /\ (S (S t)<=p<=j)%nat /\ clears s p n /\ last s a k j /\
    recorded_tag (fst (s j)) n=a /\
    ArbReplay.read s k i = fold_right Z.lor 0 (results (fst (s j)) a).
Proof.
  intros L st n a E R NZ D.
  destruct (allocated_tag _ _ _ _ _ L E NZ) as (t & m & A & _ & Tag & Tags).
  destruct (D t m A) as [Exp Gate].
  destruct (WbRobExecution.once _ _ _ _ _ _ _ L E R NZ A Exp) as (p & P & C & Cause & _).
  destruct (Gate p P C) as [G Raw].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p K ltac:(lia))) as [d H].
  pose proof (trigger d (fst (s p)) n a H ltac:(destruct Cause;auto) Raw) as F.
  destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
  pose proof (proj1 (RobPort.coordinates _ _ V I)) as N. change (n<128)%nat in N.
  pose proof (proj1 A) as [B [_ U]]. fold st n a in Tag,Tags,B,U.
  assert (Z:recorded_tag st n <> 0) by (unfold st;setoid_rewrite (Tags k ltac:(lia));rewrite <-Tag;exact NZ).
  pose proof (proj2 (WbRobHistory.tags _ _ _ _ _ _ K B N U Z)) as Run.
  assert (Active:forall h, (p<h<=k)%nat -> flag (fst (s h)) PhysicalGuard.running=true).
  { intros h Y. destruct (Nat.eq_dec h k) as [->|];[exact (WbRobCommit.running _ _ _ _ K (proj1 (proj2 E)))|apply Run;lia]. }
  destruct (latest s a k p (proj2 P) F Active) as (j & J & Last & X).
  exists t,m,p,j. split;[exact A|]. split;[lia|]. split;[exact C|]. split;[exact Last|].
  split;[rewrite (Tags j ltac:(pose proof (proj1 Last);lia));symmetry;exact Tag|].
  change ((if a =? 0 then 0 else ArbReplay.replay s a k)=fold_right Z.lor 0 (results (fst (s j)) a)). rewrite (proj2 (Z.eqb_neq _ _) NZ). exact X.
Qed.
End GprLast.
