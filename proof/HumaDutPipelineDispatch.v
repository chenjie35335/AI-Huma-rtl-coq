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
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldGap HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutArbResults HumaDutReadZero HumaDutPipelineDelivery HumaDutCsrPathRowIssue HumaDutPipelineJoint HumaDutPipelineAge HumaDutPipelineInteger HumaDutGprOpIq
 HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout HumaDutGprLastPath HumaDutRobDonePort.
From Huma Require Import HumaDutGprLastOp HumaDutGprIqFire HumaDutWbRobOrdinary
 HumaDutNpcDeepLdIqReturn HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQPlain HumaDutPipelineCompletion
 HumaDutGprOriginMatch HumaDutWbRobEdge HumaDutRobDoneIndex.
Module PipelineDispatch.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition LoadLogic GprOpIq GprIqLayout.
Definition request (n:nat) : packet_condition := fun s t _ j k =>
 (S(S t)<=j)%nat /\ forall l,(l<6)%nat -> k=arg l -> CsrPathRowIssue.tag (fst(s j)) l=Z.of_nat n.
Lemma lift (f g:Z->Prop) prev st x y w r :
 (forall a,f a -> g a) ->
 launch f prev st x y w r -> launch g prev st x y w r.
Proof.
 intros H V. assert (F:forall a b c d,GprOpIq.live f prev st x y a b c d ->
     GprOpIq.live g prev st x y a b c d).
 { intros a b c d (A&B&C). exact (conj A (conj (H a B) C)). }
 destruct V.
 - apply lane0;[apply F|];assumption.
 - apply lane1;[apply F|];assumption.
 - apply lane2;[apply F|];assumption.
 - apply lane3;[apply F|];assumption.
 - apply lane4. apply F. assumption.
 - apply lane5. apply F. assumption.
Qed.
Definition supplied (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 PipelineJoint.local s k /\
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 (forall w l r, In (w,(l,r)) mapping -> enabled (fst(s p)) w=true ->
     rob_idx (fst(s p)) w=Z.of_nat n -> issue (request n) s k p t m w r) /\
 forall j, (p<=j)%nat -> GprLast.last s a k j ->
   GprLastPath.lsu (fst(s j)) a /\
   forall w l r, In (w,(l,r)) mapping -> ArbResults.hit (fst(s j)) a l r=true ->
      rob_idx (fst(s j)) w=Z.of_nat n /\ ((p<j)%nat ->
        waiting (fst(s j)) n \/ PipelineCompletion.source s n j w).
Theorem reduce init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 GprOriginMatch.insn (GprOrigin.source s k i) mod 128=51 ->
 supplied s k i -> PipelineCompletion.supplied s k i.
Proof.
 intros L E R O [G D] t m A p P C.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 pose proof (proj1 (NpcDeepLdIqReturn.maintained _ _ _ _ K B
   (PipelineJoint.sufficient _ _ _ _ K B G))) as Resp.
 pose proof (NpcDeepLdIqReturn.isolate _ _ _ _ K B Resp) as Iso.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Run.
 pose (n:=RobPhysical.index (fst(s k)) i).
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 destruct (D _ _ A p P C) as [U W]. split.
 - intro X. exfalso.
   assert (A0:allocated_lane s p n t m).
   { destruct A as [[_ [Z Q]] Y]. split;[|exact Y]. split;[lia|].
     split;[exact Z|]. intros q H. apply Q;lia. }
   exact (Iso p n t m (proj2 P) A0 (GprIqFire.fired _ _ _ _ _ _ _ K A
     (GprLastOp.ordinary _ _ _ _ _ _ _ L E A O)) N (proj1 (Run p ltac:(lia))) X).
 - split.
   + intros w l r M X Y. refine (lift _ _ _ _ _ _ _ _ _ (U _ _ _ M X Y)).
     intros a [T H]. split;[exact T|]. intros h F Z.
     split;[exact (H _ F Z)|]. right. right.
     refine (conj (PipelineJoint.earlier s k (Nat.pred p) G ltac:(lia))
       (conj (PipelineJoint.plain s k (Nat.pred p) B ltac:(lia)) _)).
     exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ (Nat.pred p) K ltac:(lia))
       (proj1 (Run (Nat.pred p) ltac:(lia)))).
   + intros j J H. destruct (W _ J H) as [Q F]. split;[exact Q|].
     intros w l r M X. destruct (F _ _ _ M X) as [Y T]. split;[exact Y|].
     intro LT. destruct (T LT) as [Z|Z];[|exact Z].
     pose proof (proj1 H) as JK.
     pose proof (preserve init env s (S p) k n K ltac:(lia) N
       (fun q B0=>proj2 (proj2 (proj1 A)) q ltac:(lia)) (proj2 C) j ltac:(lia)) as FalseBit.
     unfold waiting in Z. unfold WbRobEdge.ready in FalseBit. fold n in Z. congruence.
Qed.
End PipelineDispatch.
