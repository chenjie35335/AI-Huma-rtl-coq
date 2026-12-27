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
From Huma Require Import HumaDutAddMove HumaDutPipelineFlow HumaDutPipelineWidth
 HumaDutPipelineBranchOwner HumaDutPipelineBranchSample HumaDutPipelineBranchPorts
 HumaDutPipelineSourceValue HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutStqDataVersion HumaDutLoadDecode HumaDutNpcFetch
 HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineWakeSource HumaDutWbRobNonzero HumaDutRobDonePhysical HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepDecision HumaDutPipelineSymmetry.
From Huma Require Import HumaDutPipelineBranchRoute HumaDutPipelineBruBusyRead
 HumaDutPipelineStoreBoth HumaDutPipelineStoreWindow.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutNpcDeepRelay HumaDutSeqCompare HumaDutMatchReplay HumaDutLoadHistory.
Module PipelineBranchConflict.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference Bus.
Definition expected (s:nat->IFF) j i x b:=StqDataVersion.fetch s (version (fst(s j)) j i x b).
Definition same (s:nat->IFF) j i x q u:=
 let a:=NpcDeepRelay.x (fst(s q)) u in let b:=NpcDeepRelay.y (fst(s q)) u in
 let f:=NpcDeepDecision.test (LoadHistory.funct3 x) in
 if x mod 128=?99 then f a b=f (expected s j i x false) (expected s j i x true)
 else a=expected s j i x false.
Lemma compare s j i x q u:test (same s j i x q u).
Proof.
 unfold same. cbv zeta. destruct (x mod 128=?99);[apply flag_test|unfold test;lia].
Qed.
Definition collision s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (NpcDeepRecord.source s k (fst(s k)) i (S q) u /\ (S q<k)%nat) /\
 NpcDeepIqHistory.path s t m q u /\
 (x mod 128=99 \/ x mod 128=103 /\ b=false) /\
 (let v:=version (fst(s k)) k i x b in 0<snd v<128 /\
 (p<q /\ z<18)%nat /\ pulse s t (snd v) p n z /\
 (17<=stamp p z)%nat /\ conflict (fst(s(stamp p z))) n /\
 PipelineBranchPorts.value (fst(s q)) u b<>StqDataVersion.fetch s v /\ ~same s k i x q u).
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
 apply and_test;[apply allocation|]. apply and_test;[apply and_test;[apply PipelineBruBusyWitness.source|unfold test;lia]|].
 apply and_test;[apply PipelineBruBusyWitness.path|]. apply and_test.
 - unfold test. destruct b;[intuition (discriminate || lia)|intuition lia].
 - apply and_test;[unfold test;lia|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply memory|]. apply and_test;[unfold test;lia|].
   apply and_test;[apply check|]. apply and_test;[unfold test;lia|].
   unfold test. destruct (compare s k i (GprOriginMatch.insn (GprOrigin.source s k i)) q u);tauto.
Qed.
Lemma original s k i:collision s k i -> PipelineBruBusyWitness.collision s k i.
Proof.
 intros (t&m&u&q&b&p&n&z&A&U&G&O&V&P&Y&J&C&_).
 exists t,m,u,q,b,p,n,z.
 exact (conj A (conj U (conj G (conj O (conj V (conj P (conj Y (conj J C)))))))).
Qed.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis S0:PipelineBranch.supported x.
Theorem route : ~collision s j i -> PipelineFlow.route env s j i.
Proof.
 intros D. refine (conj N (conj C (conj S0 _))). intros _ k l O _ _.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T _].
 destruct (PipelineBranch.classify _ _ _ _ L E N T (proj1 S0)) as [_ Ctrl].
 pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O) as B.
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T (proj1 S0) O)
   as (t&m&A&Path&Run&Z&X&Y). fold i x in X,Y,Z.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (GprPositive.no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 fold i in F. rewrite Z in F.
 assert (Ref:forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
    word st (if b then 215215 else 215200)=expected s j i x b)
    by (intros b Op;exact (PipelineBranchRoute.reference _ _ _ _ L E N C S0 b Op)).
 destruct (compare s j i x k l) as [Same|Diff].
 { unfold same in Same. cbv zeta in Same. split.
   - intro Br. fold x in Br. rewrite Br in Same. cbv zeta. fold st.
     rewrite <-(Ref false (or_introl Br)),<-(Ref true (or_introl Br)) in Same. exact Same.
   - intro Jump. fold x in Jump. rewrite Jump in Same. rewrite <-(Ref false (or_intror (conj Jump eq_refl))) in Same. exact Same. }
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
   (SharedIssue.consistent _ _ _ _ i Prev (or_intror (FrontRetired.history _ _ _ _ Prev N)))) as Insn.
 fold x in Insn.
 assert (Read:forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
   PipelineBranchPorts.value (fst(s k)) l b=word st (if b then 215215 else 215200)).
 { intros b Op. rewrite (Ref b Op).
   destruct (Z.eq_dec (PipelineBranchPorts.value (fst(s k)) l b) (expected s j i x b)) as [Eq|Ne];[exact Eq|].
   assert (Pending:let v:=version old j i x b in 0<snd v<128 ->
     PipelineStoreBoth.pending env s t (snd v) k).
   { intros v V p n z W Pulse J. right. intros d D0 Sent Idx State Bad.
     apply D. exists t,m,l,k,b,p,n,z. rewrite <-Insn.
     refine (conj A (conj (conj O (proj2 B)) (conj Path (conj Op (conj V (conj W
       (conj Pulse (conj J (conj _ (conj Ne Diff)))))))))).
     exists d. exact (conj D0 (conj Sent (conj Idx (conj State Bad)))). }
   rewrite X in Op,Pending,Y |- *.
   exact (PipelineBruBusyRead.sampled init env s j i t m k l b L E N0 A Path ltac:(lia) Run F Y Op Pending). }
 split.
 - intro Br. pose proof (Read false (or_introl Br)) as A1. pose proof (Read true (or_introl Br)) as B1.
   change (NpcDeepRelay.x (fst(s k)) l=SeqCompare.a st) in A1.
   change (NpcDeepRelay.y (fst(s k)) l=SeqCompare.b st) in B1.
   cbv zeta. fold st. now rewrite A1,B1.
 - intro Jump. exact (Read false (or_intror (conj Jump eq_refl))).
Qed.
End Control.
End PipelineBranchConflict.
