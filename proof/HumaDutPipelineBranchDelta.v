From Huma Require Import HumaDutPipelineIntegerWbCross.
From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular HumaDutPipelineLoadFlushBank HumaDutPipelineTrapEvent.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent HumaDutPipelineIntegerBundle HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineStoreSplit HumaDutPipelineLoadField.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutPipelineFiltered HumaDutPipelineLoadBundle HumaDutPipelineStoreBundle HumaDutIrqExact HumaDutPipelineIrqAdmits.
From Huma Require Import HumaDutPipelineRegularBundle HumaDutPipelineLoadCsr HumaDutPipelineSeipContinuous.
From Huma Require Import HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutEffects HumaDutLoadDecode HumaDutLoadFetch HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFence HumaDutWalkTrace HumaDutWalkPorts HumaDutRetire.
Import WalkPorts.
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutPipelineWidth HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk HumaDutPipelineWalkReport.
From Huma Require Import HumaDutPipelineLoadAccess HumaDutPipelineZicsrPermit HumaDutPipelineReturnPermit HumaDutPipelineWfiPermit HumaDutPipelineSfencePermit HumaDutPipelineFenceExact HumaDutCsrPathRequest HumaDutFenceNextFetch HumaDutPipelineDomain HumaDutPipelineSystemExclude HumaDutPipelineSystemGates.
From Huma Require Import HumaDutPipelineDataEffective HumaDutPipelineWalkRequest HumaDutLdStep HumaDutFaultFetch HumaDutReadRoute HumaDutLoadAddress.
From Huma Require Import HumaDutPipelineBranchBefore.
From Huma Require Import HumaDutPipelineBranchLow.
From Huma Require Import HumaDutPipelineAccess.
From Huma Require Import HumaDutSharedIssue HumaDutGprOriginCommit HumaDutPipelineSymmetry HumaDutPipelineBranchRoute HumaDutPipelineFlow HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutPipelineBranchUnsigned.
From Huma Require Import HumaDutPipelineBranchConflict.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcDeepRelay HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond HumaDutNpcNextMux HumaDutPipelineBranchChoice HumaDutNpc.
From Huma Require Import HumaDutMatchReplay HumaDutNpcDeepAgree HumaDutPipelineAdjacentControl HumaDutNpcDeepJalRecOperands HumaDutNpcDeepDecision HumaDutNpcDeepRaw HumaDutNpcDeepInverse HumaDutNpcDeepIqPull HumaDutNpcDeepSrcIssue HumaDutNpcNextImm HumaDutNpcNextField HumaDutPipelineBranchOwner HumaDutWbRobOrdinary HumaDutStqFastTypeLink HumaDutStqWrite HumaDutMatchExtract HumaDutPclenSharedNext HumaDutPipelineBranchFault.
From Huma Require Import HumaDutNpcNextHistory.
From Coq Require Import List ZArith Bool Lia PrimString.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Import MatchExtract WbRobRetained.
From Huma Require Import HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutPipelineBranchRead HumaDutPipelineBranchPorts HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandBranch HumaDutStqFastTypeQBOrigin HumaDutStqDataVersion HumaDutPipelineRegisterVersion HumaDutPipelineSourceValue HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineWakeSource.
From Huma Require Import HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineBruBusyRaw HumaDutPipelineBruBusyLaunch HumaDutPipelineBusyDual HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepLdIqWakeRules HumaDutPipelineStoreBoth HumaDutPipelineWakeFind.
From Coq Require Import List ZArith Bool Lia.
Import Bus.
From Huma Require Import HumaDutWbRobCommit HumaDutReadZero.
From Huma Require Import HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutNpcDeepLdIqPrf.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMask HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue HumaDutAddMove.
From Huma Require Import HumaDutPipelineOperandGrant.
From Huma Require Import HumaDutPipelineHeldWake HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastTypeQBHeldTime HumaDutPipelineJoint HumaDutCsrPathIqOperandImmediate HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmOp HumaDutStqFastTypeQBDVersion.
From Huma Require Import HumaDutPipelineCarryHistory HumaDutPipelineCarrySource HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutNpcDeepLdIqWakeLaunch HumaDutNpcDeepLdIqWakeHistory HumaDutPipelineIqRead.
From Huma Require Import HumaDutPipelineDualRead HumaDutPipelineLoadConsensus HumaDutPipelineImmediateReplay HumaDutPipelineImmediateTrace HumaDutPipelineImmediateWindow HumaDutStqFastTypeQBHeldRelay.
From Huma Require Import HumaDutWbRobLatest HumaDutWbRobEnqueue HumaDutWbRobOwner HumaDutWbRobOwned HumaDutRobDoneEnqueue HumaDutWbRobEdge HumaDutGprIqHistory HumaDutGprOpIqTree HumaDutGprOpIqRoute HumaDutPipelineIssue HumaDutGprIqStage HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutPipelineDualDecide HumaDutPipelineDualIssue HumaDutPipelineDualInteger HumaDutStateNextLocal HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutPipelineWakeEarly HumaDutStateNextProducer HumaDutPipelineWriteConflict.
From Huma Require Import HumaDutNpcDeepIqRoute HumaDutNpcDeepIqStage HumaDutGprIqMask HumaDutPipelineBruBusyRoute.
From Huma Require Import HumaDutPipelineBranchSample HumaDutPipelineOperandReference HumaDutGprPositive.
From Huma Require Import HumaDutPipelineBruBusyRead.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutPipelineBranchBundle HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay.
From Huma Require Import HumaDutPipelineBranchCross HumaDutPipelineIntegerWbBits HumaDutNpcNextImm HumaDutPc.
Module PipelineBranchDelta.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference Bus.
Definition adjacent a b c:=
 (a=b+1 /\ (b+c) mod 2=0) \/ (a=2^32-1 /\ b=0 /\ c mod 2=1).
Lemma increasing a b:0<=a<2^32 -> a<>b -> Z.lor a b=a -> 0<=b<a.
Proof.
 intros A D Or.
 assert (B:0<=b) by (apply (proj2 (proj1 (Z.lor_nonneg a b) ltac:(rewrite Or;lia)))).
 assert (Bound:b<2^32).
 { destruct (Z.eq_dec b 0) as [->|NZ];[lia|].
   apply (proj2 (Z.log2_lt_pow2 b 32 ltac:(lia))).
   destruct (Z_lt_dec (Z.log2 b) 32) as [R|R];[exact R|].
   pose proof (f_equal (fun z=>Z.testbit z (Z.log2 b)) Or) as Eq. cbn beta in Eq.
   rewrite Z.lor_spec,(Z.bit_log2 b ltac:(lia)),Bool.orb_true_r in Eq.
   rewrite <-(Z.mod_small a _ A),Z.mod_pow2_bits_high in Eq by lia. discriminate. }
 pose proof (proj1 (PipelineIntegerWbBits.low a b 32 ltac:(lia) Or)) as H.
 rewrite (Z.mod_small a _ A),(Z.mod_small b (2^32) ltac:(lia)) in H. lia.
Qed.
Lemma jump a b c:0<=a<2^32 -> a<>b -> Z.lor a b=a ->
 ((a-b+(b+c) mod 2) mod 2^32<2 <-> adjacent a b c).
Proof.
 intros A D O. pose proof (increasing _ _ A D O) as R.
 pose proof (Z.mod_pos_bound (b+c) 2 ltac:(lia)).
 unfold adjacent. destruct (Z.eq_dec (a-b+(b+c) mod 2) (2^32)) as [H0|H0].
 - assert (b=0) by lia. subst b. rewrite H0,Z.mod_same by lia. rewrite Z.add_0_l in *. lia.
 - rewrite Z.mod_small by lia. split;[intro;left;lia|].
   intros [[X Y]|[X [-> Y]]];[lia|]. rewrite Z.add_0_l in *. lia.
Qed.
Definition accepts x a b:=if x mod 128=?99 then NpcNextImm.immediate x mod 2^32=4
 else adjacent a b (NpcNextImm.immediate x).
Definition harmful s k i :=
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 exists t m u q b p n z,
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m /\
 (NpcDeepRecord.source s k (fst(s k)) i (S q) u /\ (S q<k)%nat) /\
 NpcDeepIqHistory.path s t m q u /\
 (x mod 128=99 \/ x mod 128=103 /\ b=false) /\
 (let v:=version (fst(s k)) k i x b in 0<snd v<128 /\
 (p<q /\ z<18)%nat /\ pulse s t (snd v) p n z /\
 (17<=stamp p z)%nat /\ conflict (fst(s(stamp p z))) n /\
 PipelineBranchPorts.value (fst(s q)) u b<>StqDataVersion.fetch s v /\ PipelineIntegerWbCross.changed s (stamp p z) q (fst v) n (snd v) /\ ~PipelineBranchConflict.same s k i x q u /\
 ~accepts x (PipelineIntegerReplay.merged s (stamp p z) (snd v)) (StqDataVersion.fetch s v)).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis B:PipelineBranch.supported x.
Definition check:=PipelineBranchBundle.sensitive env s j -> ~harmful s j i.
Lemma relay_range k l:(k<j)%nat -> 0<=NpcDeepRelay.x (fst(s k)) l<2^32.
Proof.
 intro K. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 destruct l.
 - exact (proj1 (PhysicalPc.get _ _ H 332099 32 650 806 ltac:(vm_compute;auto))).
 - exact (proj1 (PhysicalPc.get _ _ H 332184 32 650 805 ltac:(vm_compute;auto))).
Qed.
Lemma sampled t m u q:
 allocated_lane s j (RobPhysical.index old i) t m ->
 NpcDeepRecord.source s j old i (S q) u -> (S q<j)%nat ->
 NpcDeepIqHistory.path s t m q u -> x mod 128=103 ->
 let v:=version old j i x false in 0<snd v<128 ->
 NpcDeepRelay.x (fst(s q)) u=NpcDeepLdIqNetworks.read (fst(s q)) (snd v).
Proof.
 intros A O J Path Op v V.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
   (SharedIssue.consistent _ _ _ _ i Prev (or_intror (FrontRetired.history _ _ _ _ Prev N)))) as X.
 assert (Legal:NpcDeepVector.legal (MatchReplay.dispatched s j i mod 128)) by (rewrite X;exact (proj1 B)).
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T Legal O)
   as (a&l&Alloc&_&Run&Z&Y&Ty).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Prev A Alloc) as [<- <-].
 pose proof (GprPositive.no_fault _ _ _ _ _ Prev I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 rewrite Y in Ty. fold i in Z,F. unfold v,x in V |- *. unfold x in Op. rewrite Z in F,Op,V |- *.
 exact (PipelineBranchCross.sampled init env s j i _ _ _ _ false L E N0 A Path ltac:(lia) Run F Ty
   (or_intror (conj Op eq_refl)) V).
Qed.
Lemma interpret t m u q b p n:
 PipelineBranchBundle.sensitive env s j ->
 allocated_lane s j (RobPhysical.index old i) t m ->
 NpcDeepRecord.source s j old i (S q) u -> (S q<j)%nat ->
 NpcDeepIqHistory.path s t m q u ->
 (x mod 128=99 \/ x mod 128=103 /\ b=false) ->
 let v:=version old j i x b in 0<snd v<128 ->
 PipelineBranchPorts.value (fst(s q)) u b<>StqDataVersion.fetch s v ->
 PipelineIntegerWbCross.changed s p q (fst v) n (snd v) ->
 (PipelineBranchBundle.effect env s j <->
 accepts x (PipelineIntegerReplay.merged s p (snd v)) (StqDataVersion.fetch s v)).
Proof.
 intros S0 A O J Path Op v V Diff Ch.
 unfold PipelineBranchBundle.effect,accepts. fold i old x.
 destruct (Z.eqb_spec (x mod 128) 99) as [Br|Jr];[reflexivity|].
 destruct Op as [Op|[Op ->]];[contradiction|].
 assert (Eq:NpcDeepRelay.x (fst(s q)) u=PipelineIntegerReplay.merged s p (snd v)).
 { rewrite (sampled _ _ _ _ A O J Path Op V). destruct Ch as (_&_&r&f&_&_&_&Read&_). exact Read. }
 pose proof (PipelineIntegerWbBits.grows s p q n v ltac:(lia) Ch) as G.
 change (NpcDeepRelay.x (fst(s q)) u<>StqDataVersion.fetch s v) in Diff.
 rewrite <-Eq in G |- *.
 rewrite <-(jump _ _ _ (relay_range q u ltac:(lia)) Diff G).
 split.
 - intro F. exact (F q u O).
 - intro D. assert (Target:PipelineBranchBefore.target env s j).
   { apply (proj2 (PipelineBranchBundle.issue _ _ _ _ L E N0 T B q u S0 O)).
     unfold PipelineBranchBundle.issued. fold old i x. rewrite (proj2 (Z.eqb_neq _ _) Jr).
     apply (PipelineBranchBundle.jalr_delta env s j). exact D. }
   intros k l Src. pose proof (proj1 (PipelineBranchBundle.issue _ _ _ _ L E N0 T B k l S0 Src) Target) as F.
   unfold PipelineBranchBundle.issued in F. fold old i x in F. rewrite (proj2 (Z.eqb_neq _ _) Jr) in F.
   apply (PipelineBranchBundle.jalr_delta env s j). exact F.
Qed.
Lemma original:harmful s j i -> PipelineBranchCross.collision s j i.
Proof.
 intros (t&m&u&q&b&p&n&z&A&J&G&Op&V&W&P&Time&C&D&Ch&Diff&_).
 exists t,m,u,q,b,p,n,z. repeat first [assumption|split].
Qed.
Theorem exact:PipelineBranchCross.check env s j <-> check.
Proof.
 split.
 - intros H S0 Bad. pose proof (H S0 (original Bad)) as F.
   destruct Bad as (t&m&u&q&b&p&n&z&A&[O J]&G&Op&V&W&P&Time&C&D&Ch&Diff&Ne).
   exact (Ne (proj1 (interpret t m u q b (stamp p z) n S0 A O J G Op V D Ch) F)).
 - intros H S0 (t&m&u&q&b&p&n&z&A&[O J]&G&Op&V&W&P&Time&C&D&Ch&Diff).
   apply (proj2 (interpret t m u q b (stamp p z) n S0 A O J G Op V D Ch)).
   assert (Dec:forall x a b,accepts x a b \/ ~accepts x a b).
   { intros w a y. unfold accepts,adjacent. destruct (w mod 128=?99);lia. }
   destruct (Dec x (PipelineIntegerReplay.merged s (stamp p z) (snd (version old j i x b)))
     (StqDataVersion.fetch s (version old j i x b))) as [Y|Y];[exact Y|].
   exfalso. apply (H S0). exists t,m,u,q,b,p,n,z. repeat first [assumption|split].
Qed.
Definition checks:=
 (PipelineRegularBundle.ports s j <-> PipelineBranchBundle.ready env s j /\ check) /\
 (CsrIrq.arbitration old st ->
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>24%nat -> PhysicalEvent.passes st n) /\
   (PhysicalEvent.passes st 24 <-> check) /\
   (PhysicalEvent.passes st 24 <-> PipelineBranchBefore.target env s j) /\
   ((~PipelineBranchBundle.sensitive env s j \/ ~harmful s j i \/ (j<20)%nat) ->
    PipelineRegularBundle.ports s j)).
Theorem individual:checks.
Proof.
 destruct (PipelineBranchCross.individual _ _ _ _ L E N0 T B) as [Ports Rest].
 split.
 - rewrite <-exact. exact Ports.
 - intro Arb. destruct (Rest Arb) as (Controls&Next&Target&Quick).
   split;[exact Controls|]. split;[exact (iff_trans Next exact)|].
   split;[exact Target|]. intros [S0|[C|Y]].
   + apply Quick;now left.
   + apply Ports. split.
     * exact (proj1 (PipelineBranchBundle.access _ _ _ _ L E N0 T B) Arb).
     * apply (proj2 exact). exact (fun _=>C).
   + apply Quick;now right;right.
Qed.
End Trace.
End PipelineBranchDelta.
