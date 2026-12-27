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
Module PipelineDualWitness.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference.
(* Finite search only: no excluded middle or assumption on unbounded traces. *)
Definition collision s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (u<6 /\ S q<k)%nat /\ GprIqGrant.route s t m q (GprIqLayout.arg u) /\
 (x mod 128=51 \/ x mod 128=19 /\ b=false) /\
 (let v:=version (fst(s k)) k i x b in 0<snd v<128 /\
 (p<q /\ z<18)%nat /\ pulse s t (snd v) p n z /\
 (17<=stamp p z)%nat /\ conflict (fst(s(stamp p z))) n).
Lemma decide s k i:test (collision s k i).
Proof.
 unfold collision. cbv zeta.
 apply (bounded k);[intros t (m&u&q&b&p&n&z&[[T _] _]&_);lia|intro t].
 apply (bounded 8%nat);[intros m (u&q&b&p&n&z&[_ [[M _] _]]&_);exact M|intro m].
 apply (bounded 6%nat);[intros u (q&b&p&n&z&_&[U _]&_);exact U|intro u].
 apply (bounded k);[intros q (b&p&n&z&_&[_ Q]&_);lia|intro q].
 apply either. intro b.
 apply (bounded k);[intros p (n&z&_&[_ Q]&_&_&_&[P _]&_);lia|intro p].
 apply (bounded 128%nat);[intros n (z&_&_&_&_&_&_&(_&_&_&_&[[[[T _] _] _] _]&_)&_);exact T|intro n].
 apply (bounded 18%nat);[intros z (_&_&_&_&_&[_ Z]&_);exact Z|intro z].
 apply and_test;[apply allocation|]. apply and_test;[unfold test;lia|].
 apply and_test;[apply route|]. apply and_test.
 - unfold test. destruct b;[intuition (discriminate || lia)|intuition lia].
 - apply and_test;[unfold test;lia|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply memory|]. apply and_test;[unfold test;lia|apply check].
Qed.
Lemma exact_test s k i: PipelineDualIssue.unambiguous s k i <-> ~collision s k i.
Proof.
 split.
 - intros B (t&m&u&q&b&p&n&z&A&U&G&O&V&P&Y&J&d&D&F&X&R&C).
   exact (B t m A u q U G b O V p n z P Y J d D F X R C).
 - intros B t m A u q U G b O v V p n z P Y J d D F X R C.
   apply B. exists t,m,u,q,b,p,n,z.
   refine (conj A (conj U (conj G (conj O (conj V (conj P (conj Y (conj J _)))))))).
   exists d. exact (conj D (conj F (conj X (conj R C)))).
Qed.
(* The two loads must concern the physical register generation of this
   particular instruction. Equal payloads or unrelated queue slots cannot
   satisfy this witness. No converse from a collision to a failure is used. *)
Definition ambiguity env s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (u<6 /\ S q<k)%nat /\ GprIqGrant.route s t m q (GprIqLayout.arg u) /\
 (x mod 128=51 \/ x mod 128=19 /\ b=false) /\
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
Theorem classify:PipelineArithmetic.decoded env s k ->
 (forall r,(17<=r<=24 \/ 62<=r<=70)%nat -> PhysicalEvent.passes (fst(s(S k))) r) \/
 ambiguity env s k i.
Proof.
 intro K. destruct (decide s k i) as [A|A].
 - right. exact (refine_collision A).
 - left. exact (PipelineDualInteger.priority_clear _ _ _ _ L N0 E
      (or_introl (or_intror (proj2 (exact_test _ _ _) A))) K).
Qed.
Theorem necessary:PipelineArithmetic.decoded env s k ->
 forall r,(17<=r<=24 \/ 62<=r<=70)%nat -> ~PhysicalEvent.passes (fst(s(S k))) r ->
 (r=69%nat \/ r=70%nat) /\ ~PipelineDirect.free s k i x /\ ambiguity env s k i.
Proof.
 intros K r R Fail.
 pose proof (proj1 K) as C. pose proof (proj2 K) as Op.
 assert (M:StqFastTypeQNoA.rv32im s k) by (intros t m T;apply N0;lia).
 split.
 - destruct (le_dec r 68);[|lia]. exfalso. apply Fail.
   exact (PipelineIntegerReport.controls _ _ _ _ L M E C Op r ltac:(lia)).
 - split.
   + intro F. apply Fail. exact (PipelineDualChecker.main _ _ _ _ L E N0 Op C (or_intror F) r R).
   + destruct (classify K) as [A|A];[exact (False_rect _ (Fail (A r R)))|exact A].
Qed.
End Step.
End PipelineDualWitness.
