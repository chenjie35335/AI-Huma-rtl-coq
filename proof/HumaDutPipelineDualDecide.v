From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutLoadCore
 HumaDutReadZero.
From Huma Require Import HumaDutReadZero HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqPrf HumaDutStqFastTypeQNoA HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldWideTime
 HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandMask
 HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue HumaDutAddMove.

From Huma Require Import HumaDutPipelineOperandGrant.

From Huma Require Import HumaDutPipelineHeldWake HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock
 HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastTypeQBHeldTime HumaDutPipelineJoint
 HumaDutCsrPathIqOperandImmediate HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmOp
 HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutPipelineCarryHistory HumaDutPipelineCarrySource HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutPipelineBusyDual HumaDutNpcDeepStaTlbBusyEffective
 HumaDutNpcDeepLdIqWakeLaunch HumaDutNpcDeepLdIqWakeRules HumaDutMatchExtract
 HumaDutNpcDeepLdIqWakeHistory HumaDutNpcDeepLdIqNetworks HumaDutPipelineStoreBoth
 HumaDutPipelineStoreWindow HumaDutPipelineWakeFind HumaDutPipelineIqRead.
From Huma Require Import HumaDutPipelineDualRead HumaDutPipelineLoadConsensus
 HumaDutPipelineImmediateReplay HumaDutPipelineImmediateTrace HumaDutPipelineImmediateWindow
 HumaDutArithmetic HumaDutSlots HumaDutStqFastTypeQBHeldRelay.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobEnqueue HumaDutWbRobOwner
 HumaDutWbRobOwned HumaDutRobDoneEnqueue HumaDutWbRobEdge HumaDutGprIqHistory
 HumaDutGprOpIqTree HumaDutGprOpIqRoute HumaDutPipelineIssue HumaDutGprIqStage
 HumaDutPipelineLoadEqual HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdAg HumaDutLdOwnerRead
 HumaDutNpcDeepLdKeep HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast.
Module PipelineDualDecide.
Import PipelineWakeFind WbRobNonzero PipelineRegisterReference.
Lemma bounded (k:nat) (P:nat->Prop): (forall n,P n -> (n<k)%nat) ->
 (forall n,test (P n)) -> test (exists n,P n).
Proof.
 intros B A. destruct (some_test k P A) as [[n [_ H]]|N].
 - left. now exists n.
 - right. intros [n H]. apply N. exists n. exact (conj (B _ H) H).
Qed.
Lemma either (P:bool->Prop):(forall b,test (P b))->test (exists b,P b).
Proof.
 intros D. destruct (D false) as [A|A];[left;now exists false|].
 destruct (D true) as [B|B];[left;now exists true|].
 right. intros [[|] C];contradiction.
Qed.
Lemma listed {X} (xs:list X) (P:X->Prop): (forall n,test (P n)) ->
 test (exists n,In n xs /\ P n).
Proof.
 intro D. induction xs as [|x xs IH].
 - right. intros [n [[] _]].
 - destruct (D x) as [A|A];[left;exists x;split;[now left|exact A]|].
   destruct IH as [[n [B C]]|B].
   + left. exists n;split;[now right|exact C].
   + right. intros [n [[<-|H] V]];[contradiction|apply B;exists n;auto].
Qed.
Lemma flag_test (a b:bool):test (a=b).
Proof. destruct (Bool.bool_dec a b);[now left|now right]. Qed.
Lemma interval a k (f:nat->bool):test (forall q,(a<=q<k)%nat -> f q=false).
Proof.
 destruct (some_test k (fun q=>(a<=q)%nat /\ f q=true)
  (fun q=>and_test (a<=q)%nat _ ltac:(unfold test;lia) (flag_test _ _))) as [(q&Q&T&Y)|Y].
 - right. intro H. rewrite (H q ltac:(lia)) in Y. discriminate.
 - left. intros q Q. destruct (f q) eqn:X;[exfalso;apply Y;exists q;repeat split;auto;lia|reflexivity].
Qed.
Lemma allocation s k r t m:test (allocated_lane s k r t m).
Proof.
 unfold allocated_lane,WbRobLatest.last,WbRobOwner.allocated,WbRobRetained.unallocated,
   WbRobOwned.issued,WbRobEnqueue.targets,RobEnqueue.active.
 repeat first [apply and_test|apply flag_test|apply (interval _ _ (fun q=>WbRobEdge.replaced (fst(s q)) r))];unfold test;lia.
Qed.
Lemma selected st m r:test (GprOpIqRoute.selected st m r).
Proof.
 induction r;cbn [GprOpIqRoute.selected];[apply flag_test|apply and_test;[assumption|apply flag_test]].
Qed.
Lemma route s t m q arg:test (GprIqGrant.route s t m q arg).
Proof.
 unfold GprIqGrant.route.
 apply (bounded 64%nat);[intros r (p&l&[_ [R _]]&_);exact R|intro r].
 apply (bounded 7%nat);[intros p (l&_&_&_&[P _]&_);exact P|intro p].
 apply (bounded 6%nat);[intros l (_&L&_);exact L|intro l].
 unfold GprIqHistory.bound,PipelineIssue.bound,GprOpIqRoute.owns.
 repeat first [apply and_test|apply selected|apply (interval _ _ (fun i=>GprIqStage.active (fst(s i)) r))];unfold test;lia.
Qed.
Lemma different st d:test (PipelineLoadEqual.different st d).
Proof.
 destruct (listed (NpcDeepLdIqLsuPriority.inputs st d)
    (fun a=>exists b,In b (NpcDeepLdIqLsuPriority.inputs st d) /\
       PipelineLoadEqual.payload st a<>PipelineLoadEqual.payload st b)
    ltac:(intro;apply listed;intro;unfold test;lia)) as [(a&A&b&B&D)|N].
 - left. exists a,b. auto.
 - right. intros (a&b&A&B&D). apply N. exists a. split;[exact A|exists b;auto].
Qed.
Lemma memory s t v p n z:test (pulse s t v p n z).
Proof.
 unfold pulse. repeat first [apply own|apply throughout|apply and_test|apply flag_test];unfold test;lia.
Qed.
Definition conflict st n:=exists d,0<=d<64 /\ NpcDeepLdAg.sent st d=true /\
 LdOwnerRead.index st d=Z.of_nat n /\ NpcDeepLdKeep.state st d=9 /\ PipelineLoadEqual.different st d.
Lemma check st n:test (conflict st n).
Proof.
 destruct (some_test 64 (fun a=>let d:=Z.of_nat a in NpcDeepLdAg.sent st d=true /\
  LdOwnerRead.index st d=Z.of_nat n /\ NpcDeepLdKeep.state st d=9 /\ PipelineLoadEqual.different st d)
  ltac:(intro;cbv zeta;repeat first [apply and_test|apply flag_test|apply different];unfold test;lia)) as [(a&A&B)|N].
 - left. exists (Z.of_nat a). split;[lia|exact B].
 - right. intros (d&D&B). apply N. exists (Z.to_nat d). split;[lia|cbv zeta;rewrite Z2Nat.id by lia;exact B].
Qed.
End PipelineDualDecide.
