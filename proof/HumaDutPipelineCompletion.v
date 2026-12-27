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
Module PipelineCompletion.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition LoadLogic GprOpIq
 GprIqLayout StqFastTypeQBHeldOneIssue.
(* A stalled ALU may see a different producer win the shared write port.
   Only the selected ALU consumes the issue on that lane. *)
Import StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldRelay.
Definition current s j n l := PipelineAge.covers s j n l \/ PipelineJoint.held s j n l.
Lemma recent_of init env s j n l :
 DutTrace.legal init env s j -> (l<6)%nat -> current s j n l -> recent s j n l.
Proof.
 intros L B [G|G].
 - exact (PipelineAge.recent_of _ _ _ _ _ _ L B G).
 - exact (PipelineJoint.recent _ _ _ _ _ _ L G B).
Qed.
Definition source (s:nat->IFF) n j w :=
 exists l, (l<6)%nat /\ w=win l /\ selected (fst(s j)) l /\ current s j n l.
Lemma returned init env s k n j t m w :
 DutTrace.legal init env s k -> allocated_lane s k n t m ->
 (S(S t)<=j<k)%nat -> enabled (fst(s j)) w=true ->
 rob_idx (fst(s j)) w=Z.of_nat n -> source s n j w ->
 exists u l, emission s k n u l /\ (u<j)%nat /\ done (fst(s j)) l /\
   prior s j n l u.
Proof.
 intros L A J H R (l&B&->&X&Y).
 destruct (StqFastTypeQBHeldRelay.issued _ _ _ _ _ _ (prefix _ _ _ _ j L ltac:(lia))
   ltac:(lia) B (conj H X) R (recent_of init env s j n l (prefix _ _ _ _ j L ltac:(lia)) B Y)) as (u&(U&C&D&T&F&W)&P&_).
 pose proof (proj1 P) as V.
 exists u,l. split.
 - refine (conj _ (conj C (conj D (conj T (conj F _)))));[lia|].
   intros q Q. destruct (Nat.lt_ge_cases q j);[apply W|apply (proj2 (proj2 (proj1 A)))];lia.
 - exact (conj (proj2 V) (conj (conj H X) P)).
Qed.

Lemma witness init env s k n t m j st x y l a b :
 DutTrace.legal init env s k -> (n<128)%nat ->
 allocated_lane s k n t m -> (j<k)%nat -> (l<6)%nat ->
 GprOpIq.live (PipelineInteger.request n s t m j) (fst(s j)) st x y (arg l) (CsrPathRowLaunch.emit l) a b ->
 emission s k n j l.
Proof.
 intros L N A J B [E [[T R] _]]. destruct (R l B eq_refl) as [Z G].
 pose proof (PipelineInteger.resolve init env s j n l (prefix _ _ _ _ j L ltac:(lia)) ltac:(lia) N B E Z G) as F.
 refine (conj _ (conj B (conj E (conj Z (conj F _)))));[lia|].
 intros q Q. exact (proj2 (proj2 (proj1 A)) q ltac:(lia)).
Qed.

Lemma launched init env s k n t m j st x y w r :
 DutTrace.legal init env s k -> (n<128)%nat ->
 allocated_lane s k n t m -> (j<k)%nat ->
 GprOpIq.launch (PipelineInteger.request n s t m j) (fst(s j)) st x y w r ->
 exists u, emission s k n j u /\ StqFastTypeQBHeldGap.available st u.
Proof.
 intros L N A J H. destruct H as [H D|H D|H D|H D|H|H].
 - exists 0%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 0%nat _ _ L N A J ltac:(lia) H) D).
 - exists 1%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 1%nat _ _ L N A J ltac:(lia) H) D).
 - exists 2%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 2%nat _ _ L N A J ltac:(lia) H) D).
 - exists 3%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 3%nat _ _ L N A J ltac:(lia) H) D).
 - exists 4%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 4%nat _ _ L N A J ltac:(lia) H) I).
 - exists 5%nat. exact (conj (witness init env _ _ _ _ _ _ _ _ _ 5%nat _ _ L N A J ltac:(lia) H) I).
Qed.
Lemma cleared init env s k i t m p :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat -> clears s p n ->
 (WbRobLoadFire.claims (fst(s p)) n -> WbRobFall.int_hit (fst(s p)) n) ->
 WbRobFall.int_hit (fst(s p)) n.
Proof.
 intros L E R n A P C G. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 destruct (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A)) p ltac:(lia)) as [F _].
 pose proof (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p K ltac:(lia)) F) as Run.
 pose proof (WbRobFall.step init env s p n (prefix _ _ _ _ (S p) K ltac:(lia)) N Run
  (proj2 (proj2 (proj1 A)) p P) (proj1 C) (proj2 C)) as O.
 destruct O;auto.
Qed.
Lemma distinct init env s k n p j x y l r :
 DutTrace.legal init env s k -> (n<128)%nat -> (x<p /\ p<j<=k)%nat ->
 emission s k n x l -> StqFastTypeQBHeldGap.available (fst(s p)) l ->
 emission s k n y r -> prior s j n r y -> False.
Proof.
 intros L N [P J] A S B T.
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ L N A B) as [-> ->].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct T as (_&_&_&_&F&_).
 exact (StqFastTypeQBHeldGap.free _ _ H r (proj1 (proj2 B)) (proj2 (F p ltac:(lia))) S).
Qed.
Definition supplied (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 (WbRobLoadFire.claims (fst(s p)) n -> WbRobFall.int_hit (fst(s p)) n) /\
 (forall w l r, In (w,(l,r)) mapping -> enabled (fst(s p)) w=true ->
     rob_idx (fst(s p)) w=Z.of_nat n ->
     issue (PipelineInteger.request n) s k p t m w r) /\
 forall j, (p<=j)%nat -> GprLast.last s a k j ->
   GprLastPath.lsu (fst(s j)) a /\
   forall w l r, In (w,(l,r)) mapping -> ArbResults.hit (fst(s j)) a l r=true ->
      rob_idx (fst(s j)) w=Z.of_nat n /\ ((p<j)%nat -> source s n j w).
Theorem reduce init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 Prf.preg (fst(s k)) i<>0 ->
 supplied s k i -> dispatch (PipelineInteger.request (RobPhysical.index (fst(s k)) i)) s k i.
Proof.
 intros L E R Z D. split;[exact Z|]. intros t m A p P C.
 pose (n:=RobPhysical.index (fst(s k)) i).
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 destruct (D t m A p P C) as [G [U W]]. split;[exact G|]. split.
 - intros w l r M B X. exact (U _ _ _ M B X).
 - intros j J H. destruct (W j J H) as [Q Y]. split;[exact Q|].
   intros w l r M B. destruct (Y _ _ _ M B) as [X T].
   pose proof (DutEdge.previous _ _ _ _ L) as K.
   pose proof (cleared init env s k i t m p L E R A P C G) as Hit.
   destruct Hit as (v&b&c&M'&B'&X').
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j K ltac:(pose proof (proj1 H);lia))) as [d H0].
   rewrite (WbRobPacket.route _ _ _ _ _ _ H0 M) in B.
   unfold WbRobPacket.sent in B. repeat rewrite Bool.andb_true_iff in B.
   assert (En:enabled (fst(s j)) w=true) by tauto.
   destruct (Nat.eq_dec p j) as [->|Ineq];[exact (U _ _ _ M En X)|].
   pose proof (U _ _ _ M' B' X') as Launch.
   destruct (launched init env _ _ _ _ _ (Nat.pred p) _ _ _ _ _ K N A ltac:(lia) Launch) as (u&Em&Sel).
   destruct (returned init env s k n j t m w K A ltac:(pose proof (proj1 H);lia) En X (T ltac:(lia))) as (y&v0&Em'&_&_&Delay).
   exfalso. exact (distinct init env s k n p j (Nat.pred p) y u v0 K N
     ltac:(pose proof (proj1 H);lia) Em Sel Em' Delay).
Qed.

End PipelineCompletion.
