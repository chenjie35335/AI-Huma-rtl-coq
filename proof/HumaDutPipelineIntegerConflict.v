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
From Huma Require Import HumaDutPipelineDualWitness.
Module PipelineIntegerConflict.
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
 (17<=stamp p z)%nat /\ conflict (fst(s(stamp p z))) n /\
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)<>StqDataVersion.fetch s v).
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
   apply and_test;[apply memory|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply check|unfold test;lia].
Qed.
Lemma original s k i:collision s k i -> PipelineDualWitness.collision s k i.
Proof.
 intros (t&m&u&q&b&p&n&z&A&U&G&O&V&P&Y&J&C&_).
 exists t,m,u,q,b,p,n,z.
 exact (conj A (conj U (conj G (conj O (conj V (conj P (conj Y (conj J C)))))))).
Qed.
Lemma consistent s k i:~collision s k i -> PipelineDualIssue.consistent s k i.
Proof.
 intros B t m A u q U G b O v V Diff p n z P Y J d D F X R C.
 apply B. exists t,m,u,q,b,p,n,z.
 refine (conj A (conj U (conj G (conj O (conj V (conj P (conj Y (conj J (conj _ Diff))))))))).
 exists d. exact (conj D (conj F (conj X (conj R C)))).
Qed.
End PipelineIntegerConflict.
