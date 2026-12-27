From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutDecl HumaDutGuard.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutCapture HumaDutCapture0 HumaDutSlots HumaDutSlotsBank0 HumaDutPriority
 HumaDutEdge HumaDutEdgeRetire HumaDutMatchReplay HumaDutGprOrigin HumaDutGprOriginCommit
 HumaDutGprCommit HumaDutGprData HumaDutGprAddr HumaDutGprPositive HumaDutCsrEvent HumaDutCsrIrq
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontTranslation HumaDutFrontRetired HumaDutSharedIssue
 HumaDutPipelineWidth HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutNpcDeepRaw HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutExLoadReplay HumaDutChecker HumaDutCsrPathExact.
From coqutil.Z Require Import BitOps.
Import Frame Bus Capture.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobOwner HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobTransition
 HumaDutGprLast HumaDutWbRobPacket HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobCommit
 HumaDutPrf HumaDutArithmeticMask HumaDutRobDoneHistory HumaDutLoadCore HumaDutReadZero.
Module PipelineDelivery.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition GprLast LoadLogic ReadZero.
Definition gates (s:nat->IFF) k n a t :=

  forall j, (S (S t)<=j<k)%nat -> clears s j n ->
    let st:=fst (s j) in
    (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
    forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      (flag st 236994=true -> Z.land (pick st 32 (slot w 113)) (word st 165934)=0) /\ WbRobPacket.writes st w=true /\ regtag st w=a.

Definition data (s:nat->IFF) k i (accept:State->Z->Prop) :=
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
  (forall t m, allocated_lane s k n t m -> gates s k n a t) /\
  forall t m p j, allocated_lane s k n t m -> (S (S t)<=p<=j)%nat -> clears s p n ->
    last s a k j -> recorded_tag (fst (s j)) n=a ->
    accept (fst (s j)) a.

Lemma resident init env s k i t m :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> RobHistory.continuous env s (S t) k n.
Proof.
 intros L E N n [[T [X Y]] _].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 destruct (RobHistory.event_source _ _ _ _ _ L E
   (SharedIssue.redirects _ _ _ _ P (or_intror (FrontRetired.history _ _ _ _ P N))) i ltac:(lia))
   as (a&C&F&_).
 assert (a=S t).
 { destruct C as [B [_ Z]]. destruct (Nat.lt_trichotomy a (S t)) as [A|[A|A]];auto.
   - specialize (Z (S t) ltac:(lia)). unfold WbRobOwner.allocated in X. exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym X) Z)).
   - specialize (Y a ltac:(lia)). exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym F) Y)). }
 now subst a.
Qed.
Theorem reduce init env s k i accept :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 Prf.preg (fst(s k)) i<>0 -> data s k i accept -> ArithmeticMask.data s k i accept.
Proof.
 intros L E N NZ [G X]. refine (conj NZ (conj _ X)).
 intros t m B j R C. destruct (G _ _ B j R C) as [K A]. split;[exact K|].
 intros w l r M H I. destruct (A w l r M H I) as [D U]. split;[|exact U].
 destruct (proj1 (proj2 (resident _ _ _ _ _ _ _ L E N B)) j ltac:(lia)) as (Y&F&_).
 pose proof (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ j L ltac:(lia)) Y) as V.
 unfold WbRobPacket.allowed. rewrite V,F.
 destruct (flag (fst(s j)) 236994) eqn:P;[rewrite (D eq_refl)|];reflexivity.
Qed.
End PipelineDelivery.
