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
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldGap HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutArbResults HumaDutReadZero HumaDutPipelineDelivery HumaDutPipelineInteger HumaDutGprOpIq
 HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout HumaDutGprLastPath HumaDutRobDonePort.
From Huma Require Import HumaDutPipelineAge HumaDutPipelineCompletion HumaDutStqFastTypeQBHeldDest
 HumaDutArbIssue HumaDutArbExec HumaDutWbRobExclusive.
From Huma Require Import HumaDutGprIqFire HumaDutWbRobOrdinary HumaDutPipelineRecovery HumaDutStqFastTypeQBHeldCover
 HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldOnceSlot HumaDutNpcDeepLdIqReturn HumaDutWbRobEdge.
From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
Module PipelineWriteback.
Import WbRob WbRobNonzero WbRobRetained WbRobTransition PipelineCompletion LoadLogic ReadZero.
Lemma owner init env s j n w :
 DutTrace.legal init env s j -> (0<j)%nat -> (n<128)%nat ->
 enabled (fst(s j)) w=true -> rob_idx (fst(s j)) w=Z.of_nat n ->
 source s n j w -> regtag (fst(s j)) w=recorded_tag (fst(s j)) n.
Proof.
 intros L J N E Z (l&B&->&X&Y).
 destruct (StqFastTypeQBHeldRelay.issued _ _ _ _ _ _ L J B (conj E X) Z (PipelineCompletion.recent_of _ _ _ _ _ _ L B Y))
  as (u&I&(_&_&_&_&_&R)&T).
 exact (eq_sym (eq_trans (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ L N I R) T)).
Qed.
Lemma hit st a ls rs :
 ArbResults.outputs_of st a ls rs <> nil ->
 exists l r, In (l,r) (combine ls rs) /\ ArbResults.hit st a l r=true.
Proof.
 revert rs. induction ls as [|l ls IH];intros [|r rs] H;try contradiction.
 cbn [ArbResults.outputs_of] in H. destruct (ArbResults.hit st a l r) eqn:B.
 - exists l,r. split;[left;reflexivity|exact B].
 - destruct (IH rs H) as (x&y&I&T). exists x,y. split;[right;exact I|exact T].
Qed.
Definition packet (s:nat->IFF) k i (test:State->Z->Prop) :=
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 let st:=fst(s p) in
 (forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
   (flag st 236994=true -> Z.land (pick st 32 (slot w 113)) (word st 165934)=0) /\
   WbRobPacket.writes st w=true) /\
 test st a.
Definition data s k i test := PipelineDelivery.data s k i test \/ packet s k i test.
Theorem reduce init env s k i test :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 (forall t m, allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
    WbRobOrdinary.ordinary s t m) ->
 Prf.preg (fst(s k)) i<>0 -> data s k i test -> ArithmeticMask.data s k i test.
Proof.
 intros L E R O Z D. apply (PipelineDelivery.reduce _ _ _ _ _ _ L E R Z).
 destruct D as [D|D];[exact D|].
 pose (n:=RobPhysical.index (fst(s k)) i).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as No.
 destruct (PipelineRecovery.path _ _ _ _ K No) as (c&D0&G0).
 destruct (StqFastTypeQBHeldCover.combined c init env s k K No
     (FrontRetired.pending _ _ _ _ K No) D0 G0) as [Resp Waiting].
 split.
 - intros t m A p P C. destruct (D _ _ A _ P C) as [U _].
   split.
   { intro X. exfalso.
     assert (A0:allocated_lane s p n t m).
     { destruct A as [[_ [Z0 Q]] Y]. split;[|exact Y]. split;[lia|].
       split;[exact Z0|]. intros q H. apply Q;lia. }
     exact (NpcDeepLdIqReturn.isolate _ _ _ _ K No Resp p n t m (proj2 P) A0
         (GprIqFire.fired _ _ _ _ _ _ _ K A (O t m A)) N
         (proj1 (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A)) p ltac:(lia))) X). }
   intros w l r M B X.
   destruct (U _ _ _ M B X) as [F W]. refine (conj F (conj W _)).
   destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as [u [U0 [-> H0]]].
   destruct (NpcDeepLdIqReturn.at_port _ _ Resp p u n ltac:(lia) U0 B X)
     as (q&[(_&_&_&Run) Tag]&Em).
   rewrite <-Tag, <- (StqFastTypeQBHeldDest.owner init env s p n q u
     (prefix _ _ _ _ p K ltac:(lia)) N Em Run).
   destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E Z) as (t0&m0&_&Uni&Y&Tags).
   destruct (Uni t m A) as [-> ->]. exact (eq_trans (Tags p ltac:(lia)) (eq_sym Y)).
 - intros t m p j A Q C H Tag. pose proof (proj1 H) as J.
   assert (P:(S(S t)<=p<k)%nat) by lia.
   destruct (D t m A p P C) as [U Test].
   destruct (Nat.eq_dec p j) as [->|Ne];[exact Test|].
   pose proof (PipelineLsu.resolve init env s k i t m j L E R Z A (O t m A) ltac:(lia) Tag) as LSU.
   destruct (hit _ _ _ _ (proj1 (proj2 H))) as (l&r&M&B).
   destruct (GprLastPath.integer_route _ _ _ _ LSU M B) as [w W].
   exfalso. apply Ne. symmetry.
   exact (proj1 (PipelineLastHit.same init env s k i t m p j w l r L E R Z A
      (O t m A) Q C H Tag W B)).
Qed.
End PipelineWriteback.
