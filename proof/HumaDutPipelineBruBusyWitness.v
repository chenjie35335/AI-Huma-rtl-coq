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
From Huma Require Import HumaDutPipelineDualDecide HumaDutPipelineDualIssue
 HumaDutPipelineDualInteger HumaDutPipelineDualChecker HumaDutPipelineLoadHazard
 HumaDutPipelineArithmetic HumaDutPipelineDirect HumaDutPipelineFetchReport
 HumaDutCsrEvent HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutGprPositiveLookup
 HumaDutPipelineIntegerReport HumaDutStateNextLocal HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutPipelineWakeEarly HumaDutStateNextProducer HumaDutPipelineStoreResidency HumaDutPipelineWriteConflict.
From Huma Require Import HumaDutNpcDeepIqRoute HumaDutNpcDeepIqStage HumaDutNpcDeepIqHistory
 HumaDutGprIqMask HumaDutNpcDeepRecord HumaDutPipelineBranch HumaDutPipelineFlow HumaDutPipelineBruBusyChecker
 HumaDutPipelineBruBusyFault HumaDutPipelineBruBusyRoute HumaDutPipelineWalk HumaDutGprOriginCommit
 HumaDutSharedIssue HumaDutFrontRetired HumaDutKnownMismatch HumaDutChecker HumaDutCsrPathExact.
Module PipelineBruBusyWitness.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference.
Lemma owner st g k l:test (GprIqMask.owner st g k l).
Proof.
 apply and_test;[unfold test;lia|].
 destruct (some_test k (fun a=>pick st 1 (g a)<>Z.b2z (Nat.eqb l a)) ltac:(intro;unfold test;lia)) as [(a&A&X)|No].
 - right. intro D. exact (X (D a A)).
 - left. intros a A. destruct (Z.eq_dec (pick st 1 (g a)) (Z.b2z (Nat.eqb l a))) as [Y|Y];[exact Y|].
   exfalso. apply No. exists a. exact (conj A Y).
Qed.
Lemma selected st m r:test (NpcDeepIqRoute.selected st m r).
Proof.
 induction r;cbn [NpcDeepIqRoute.selected];[apply flag_test|apply and_test;[assumption|apply flag_test]].
Qed.
Lemma path s t m q u:test (NpcDeepIqHistory.path s t m q u).
Proof.
 unfold NpcDeepIqHistory.path.
 apply (bounded 32%nat);[intros r (p&[_ [R _]]&_);exact R|intro r].
 apply (bounded 5%nat);[intros p (_&_&[P _]&_);exact P|intro p].
 unfold NpcDeepIqHistory.bound,PipelineIssue.bound,NpcDeepIqRoute.owns.
 repeat first [apply owner|apply selected|apply (interval _ _ (fun i=>NpcDeepIqStage.active (fst(s i)) r))|apply and_test];unfold test;lia.
Qed.
Lemma source s k i q u:test (NpcDeepRecord.source s k (fst(s k)) i (S q) u).
Proof.
 unfold NpcDeepRecord.source. match goal with |- test (@eq _ ?a ?b) =>
   assert (D:{a=b}+{a<>b}) by (repeat decide equality);destruct D;[now left|now right] end.
Qed.
(* Finite search only: no excluded middle or assumption on unbounded traces. *)
Definition collision s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (NpcDeepRecord.source s k (fst(s k)) i (S q) u /\ (S q<k)%nat) /\
 NpcDeepIqHistory.path s t m q u /\
 (x mod 128=99 \/ x mod 128=103 /\ b=false) /\
 (let v:=version (fst(s k)) k i x b in 0<snd v<128 /\
 (p<q /\ z<18)%nat /\ pulse s t (snd v) p n z /\
 (17<=stamp p z)%nat /\ conflict (fst(s(stamp p z))) n).
Lemma decide s k i:test (collision s k i).
Proof.
 unfold collision. cbv zeta.
 apply (bounded k);[intros t (m&u&q&b&p&n&z&[[T _] _]&_);lia|intro t].
 apply (bounded 8%nat);[intros m (u&q&b&p&n&z&[_ [[M _] _]]&_);exact M|intro m].
 apply either. intro u.
 apply (bounded k);[intros q (b&p&n&z&_&[_ Q]&_);lia|intro q].
 apply either. intro b.
 apply (bounded k);[intros p (n&z&_&[_ Q]&_&_&_&[P _]&_);lia|intro p].
 apply (bounded 128%nat);[intros n (z&_&_&_&_&_&_&(_&_&_&_&[[[[T _] _] _] _]&_)&_);exact T|intro n].
 apply (bounded 18%nat);[intros z (_&_&_&_&_&[_ Z]&_);exact Z|intro z].
 apply and_test;[apply allocation|]. apply and_test;[apply and_test;[apply source|unfold test;lia]|].
 apply and_test;[apply path|]. apply and_test.
 - unfold test. destruct b;[intuition (discriminate || lia)|intuition lia].
 - apply and_test;[unfold test;lia|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply memory|]. apply and_test;[unfold test;lia|apply check].
Qed.
(* The two loads must concern the physical register generation of this
   particular instruction. Equal payloads or unrelated queue slots cannot
   satisfy this witness. No converse from a collision to a failure is used. *)
Definition ambiguity env s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (NpcDeepRecord.source s k (fst(s k)) i (S q) u /\ (S q<k)%nat) /\
 NpcDeepIqHistory.path s t m q u /\
 (x mod 128=99 \/ x mod 128=103 /\ b=false) /\
 (let v:=version (fst(s k)) k i x b in 0<snd v<128 /\
 (p<q /\ z<18)%nat /\ pulse s t (snd v) p n z /\
 exists a d y,stamp p z=S(S a) /\ (17<=S(S a) /\ S(S a)+3<=k)%nat /\
 PipelineWakeEarly.interval s (S(S a)) t (snd v) n /\
 StateNextProducer.mem_result (fst(s(S(S a)))) n (snd v) y /\
 0<=d<64 /\ NpcDeepLdAg.sent (fst(s(S(S a)))) d=true /\
 LdOwnerRead.index (fst(s(S(S a)))) d=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s(S(S a)))) d=9 /\
 PipelineLoadEqual.different (fst(s(S(S a)))) d /\ PipelineLoadHazard.cause env s d a).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let i:=Slots.slot (env (S k)).
Let x:=GprOriginMatch.insn (GprOrigin.source s k i).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) (fst(s k)) i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S k).
Let N:=StqFastTypeQNoA.plain _ _ _ _ L N0.
Lemma refine_collision:collision s k i -> ambiguity env s k i.
Proof.
 intros (t&m&u&q&b&p&n&z&A&[U Q]&G&O&V&[P Z]&Y&J&d&D&Sent&Idx&B&C).
 pose proof (proj1 (RobPhysical.event _ _ _ _ _ L E)) as I.
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [R|R].
   - destruct Y as (_&_&_&_&_&H).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S p)) L ltac:(lia))
       (proj1 (proj1 (H (S(S p)) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power init env s k i t m L E I N A (S p) ltac:(lia)). }
 destruct (PipelineWakeFind.selected init env s (S k) t _ p n z L N ltac:(lia) Power Z Y)
   as [R [T [y M]]].
 exists t,m,u,q,b,p,n,z.
 refine (conj A (conj (conj U Q) (conj G (conj O (conj V (conj (conj P Z) (conj Y _))))))).
 destruct (stamp p z) as [|[|a]] eqn:H;try lia.
 exists a,d,y.
 split;[reflexivity|]. split;[lia|]. refine (conj T (conj M (conj D (conj Sent (conj Idx (conj B (conj C _))))))).
 exact (PipelineLoadHazard.trace init env s a d
   (WbRobRetained.prefix _ _ _ _ (S(S a)) L ltac:(lia))
   ltac:(intros r l X;apply N;lia) D Sent B C).
Qed.
Theorem classify :
 word (fst(s k)) 89879=0 -> IrqWinner.admits (fst(s k)) -> PipelineBranch.supported x ->
 PipelineDirect.direct (fst(s k)) -> word (fst(s(S k))) 215646=0 ->
 ~KnownMismatch.seip env s k i ->
 PhysicalChecker.checked (fst(s(S k))) \/ ambiguity env s k i.
Proof.
 intros F I B Direct Al SE. destruct (decide s k i) as [Y|No];[right;exact (refine_collision Y)|left].
 pose proof (PipelineDirect.fetched _ _ _ _ L (conj F (conj I Direct))) as Ft.
 pose proof (proj2 (PipelineBruBusyFault.clear _ _ _ _ L E N0 F I B) (conj Ft Al)) as NoTrap.
 assert (C:OrdinaryEntry.clear (fst(s k)) (fst(s(S k)))) by exact (conj F (conj I NoTrap)).
 assert (M:StqFastTypeQNoA.rv32im s k) by (intros u v H;apply N0;lia).
 apply (PipelineFlow.checker _ _ _ _ L E). split.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P M)))) as X.
   fold x in X. rewrite <-X in B.
   apply (PipelineBruBusyRoute.history _ _ _ _ L E N0 C B).
   intros q u U t m A G b Op v V p n z W Pulse J. right.
   intros d D Sent Idx State Diff. apply No. exists t,m,u,q,b,p,n,z.
   pose proof (proj1 (PipelineFlow.entry _ _ _ _ L E C)) as T.
   pose proof (proj2 (PipelineBranch.classify _ _ _ _ L E M T (proj1 B))) as Ctrl.
   pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl U) as Q.
   fold i x. rewrite <-X. refine (conj A (conj (conj U (proj2 Q)) (conj G (conj Op (conj V (conj W (conj Pulse (conj J _)))))))).
   exists d. exact (conj D (conj Sent (conj Idx (conj State Diff)))).
 - split;[|exact (proj2 (KnownMismatch.seip_iff _ _ _ _) SE)].
   destruct Direct as [Bare|Machine].
   + exact (PipelineWalk.bypass _ _ _ _ L E M Bare).
   + exact (PipelineWalk.machine _ _ _ _ L E M Machine
      (fun A=>False_rect _ (PipelineBruBusyChecker.no_data _ _ _ B A))).
Qed.
End Step.
End PipelineBruBusyWitness.
