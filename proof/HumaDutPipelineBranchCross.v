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
Module PipelineBranchCross.
Import PipelineBranchPorts.
Theorem sampled init env s j i t m k l b :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l -> (k<Nat.pred j)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 StqWrite.cut z 8 1=0 -> StqFastTypeLink.kind z=NpcDeepRaw.classify (x mod 128) ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 0<snd v<128 ->
 value (fst(s k)) l b=NpcDeepLdIqNetworks.read (fst(s k)) (snd v).
Proof.
 intros L E N A Path K Run z x F Ty Op v D.
 assert (R:StqFastTypeQNoA.rv32im s j) by (intros p n B;apply N;lia).
 assert (T:(S t<k)%nat) by (destruct Path as (a&p&[B _]&_);lia).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 pose proof (proj1 (proj2 A)) as Act. pose proof (proj1 Act) as I.
 assert (Running:forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true)
   by (intros;apply Run;lia).
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 destruct (PipelineBranchRead.wires _ _ _ _ H I
   (PipelineBranchRead.arrived _ _ _ _ _ _ _ Lk Running Path)) as (R1&R2&E1&E2).
 assert (En:cut (packet (fst(s k)) l) (if b then 124 else 125) 1=1).
 { unfold packet. destruct Op as [O|[O ->]];rewrite O in Ty.
   - destruct (CsrPathIqOperandBranch.sent _ _ _ _ _ Lt I O F Ty) as [B C].
     destruct b;[rewrite E2,C;reflexivity|rewrite E1;exact B].
   - apply Z.eqb_eq. pose proof (NpcDeepSrcIssue.trace _ _ _ _ _ _ _ Lk Running Path (or_intror Ty)) as Use.
     change (NpcDeepRelay.src (fst(s k)) l=(StqFastTypeLink.kind z=?2)) in Use. rewrite Ty in Use. exact Use. }
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) Act) as (r&U&_).
 destruct (CsrPathIqOperandMap.tags _ _ _ _ _ _ _ Lt Act U R1 R2) as (p&W&Names).
 assert (B:x mod 128<>55) by lia.
 pose proof (Names F b (fun _=>B)) as Name.
 fold z x in Name. rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W) in Name.
 destruct (PipelineBranchPorts.read _ _ _ _ l b Lk En) as [Range X].
 assert (Tag:Bus.word (fst(s(S t))) (NpcDeepLdIqWakeRules.source b m)=snd v).
 { destruct b;[exact (eq_trans (eq_sym R2) Name)|exact (eq_trans (eq_sym R1) Name)]. }
 unfold packet in Range,X. rewrite Name in Range,X. fold v in Range,X.
 rewrite X,(proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)). reflexivity.
Qed.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference Bus.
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
 PipelineBranchPorts.value (fst(s q)) u b<>StqDataVersion.fetch s v /\ PipelineIntegerWbCross.changed s (stamp p z) q (fst v) n (snd v) /\ ~PipelineBranchConflict.same s k i x q u).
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

Definition check:=PipelineBranchBundle.sensitive env s j -> collision s j i -> PipelineBranchBundle.effect env s j.
Lemma narrow:PipelineBranchConflict.collision s j i -> collision s j i.
Proof.
 intros (t&m&u&q&b&p&n&z&A&[O J]&Path&Op&V&W&P&Time&C&D&Diff).
 exists t,m,u,q,b,p,n,z.
 refine (conj A (conj (conj O J) (conj Path (conj Op (conj V (conj W (conj P (conj Time (conj C (conj D (conj _ Diff))))))))))).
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
 apply (PipelineIntegerWbCross.later _ _ _ _ L E N0 t m q b p n z A ltac:(destruct Path as (a&l&[U _]&_);lia) V W P).
 - rewrite Y in Ty. fold i in Z,F,Op,V,D |- *. rewrite Z in F,Op,V,D |- *.
   intro Bad. apply D. exact (eq_trans (sampled init env s j i _ _ _ _ b L E N0 A Path ltac:(lia) Run F Ty Op V) Bad).
Qed.
Theorem exact:PipelineBranchBundle.check env s j <-> check.
Proof.
 split.
 - intros G S0 (t&m&u&q&b&p&n&z&A&J&Path&Op&V&W&P&Time&C&D&_&Diff).
   apply (G S0). exists t,m,u,q,b,p,n,z. repeat first [assumption|split].
 - intros G S0 H. exact (G S0 (narrow H)).
Qed.
Definition checks:=
 (PipelineRegularBundle.ports s j <-> PipelineBranchBundle.ready env s j /\ check) /\
 (CsrIrq.arbitration old st ->
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>24%nat -> PhysicalEvent.passes st n) /\
   (PhysicalEvent.passes st 24 <-> check) /\
   (PhysicalEvent.passes st 24 <-> PipelineBranchBefore.target env s j) /\
   ((~PipelineBranchBundle.sensitive env s j \/ ~collision s j i \/ (j<20)%nat) ->
    PipelineRegularBundle.ports s j)).
Theorem individual:checks.
Proof.
 destruct (PipelineBranchBundle.individual _ _ _ _ L E N0 T B) as [Ports Rest].
 split.
 - rewrite <-exact. exact Ports.
 - intro Arb. destruct (Rest Arb) as (Controls&Next&Target&Quick).
   split;[exact Controls|]. split;[exact (iff_trans Next exact)|].
   split;[exact Target|]. intros [S0|[C|Y]];apply Quick;[now left|right;left|now right;right].
   intro H. exact (C (narrow H)).
Qed.
End Trace.
End PipelineBranchCross.
