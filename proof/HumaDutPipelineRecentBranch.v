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
From Huma Require Import HumaDutPipelineIntegerGrowth HumaDutPipelineIntegerRaised
 HumaDutPipelineBranchDelta HumaDutPipelineImmSaturated HumaDutGprPositiveOp
 HumaDutGprPositiveLookup HumaDutGprPositivePins HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineRecentValue HumaDutPipelineRecentOperands
 HumaDutPipelineConsumer HumaDutPipelineBranchSaturated.
Module PipelineRecentBranch.
Import PipelineRecentValue PipelineRecentOperands.

Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference Bus.
Import PipelineIntegerRaised PipelineIntegerGrowth.

Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ver b:=version old j i x b.
Let src b:=StqDataVersion.fetch s (ver b).
Let tag b:=snd (ver b).
Let get q l b:=PipelineBranchPorts.value (fst(s q)) l b.

Let alt b:=alternate s (ver b).
Definition closed:=
 if x mod 128=?99 then
 let test:=NpcDeepDecision.test (LoadHistory.funct3 x) in
 let y:=test (src false) (src true) in
 (NpcNextImm.immediate x mod 2^32=?4) ||
 ((tag false=?tag true) && (src false=?src true)) ||
 (Bool.eqb (test (alt false) (src true)) y &&
  Bool.eqb (test (src false) (alt true)) y &&
  Bool.eqb (test (alt false) (alt true)) y)
 else (x mod 128=?103) &&
 let a:=alt false in let b:=src false in let c:=NpcNextImm.immediate x in
 (a=?b) || ((a=?b+1) && ((b+c) mod 2=?0)) ||
 ((a=?2^32-1) && (b=?0) && (c mod 2=?1)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis B:PipelineBranch.supported x.
Lemma sample t m q l b:
 allocated_lane s j (RobPhysical.index old i) t m ->
 NpcDeepRecord.source s j old i (S q) l -> (S q<j)%nat ->
 NpcDeepIqHistory.path s t m q l ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 possible s (ver b) (get q l b).
Proof.
 intros A O J Path Op.
 destruct (Z.eq_dec (get q l b) (src b)) as [Eq|Ne];[now left|].
 right. destruct (Z.eq_dec (get q l b) (alt b)) as [Eq|Diff];[exact Eq|].
 exfalso. apply Ne.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
   (SharedIssue.consistent _ _ _ _ i Prev (or_intror (FrontRetired.history _ _ _ _ Prev N)))) as X.
 assert (Legal:NpcDeepVector.legal (MatchReplay.dispatched s j i mod 128)) by (rewrite X;exact (proj1 B)).
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T Legal O)
   as (a&u&Alloc&_&Run&Z&Y&Ty).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ Prev A Alloc) as [<- <-].
 pose proof (GprPositive.no_fault _ _ _ _ _ Prev I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 rewrite Y in Ty. fold i in Z,F. rewrite Z in F.
 assert (Phys:0<=tag b<128 /\
    get q l b=(if tag b=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (tag b))).
 { unfold tag,ver,x in *;rewrite Z in Op |- *.
   exact (PipelineBranchSample.physical init env s j i t m q l b L E N A Path ltac:(lia) Run F Ty Op). }
 destruct Phys as [V Read].
 assert (Pending:0<tag b<128 -> PipelineStoreBoth.pending env s t (tag b) q).
 { intros R p n z W Pulse Time. exfalso. apply Diff.
   rewrite (proj2 (Z.eqb_neq (tag b) 0) ltac:(lia)) in Read. rewrite Read in Ne |- *.
   pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 t m q b p n z A ltac:(destruct Path as (a&h&[W0 _]&_);lia) R W Pulse Ne) as Ch.
   exact (PipelineRecentValue.value _ _ _ _ L E N0 t n p z q b
     (PipelineConsumer.execute env s j t m q b A (or_intror (conj Op (ex_intro _ l (conj O Path)))) R)
     ltac:(lia) Pulse Ch). }
 unfold tag,src,ver,x in Pending,Op |- *. rewrite Z in Pending,Op |- *.
 exact (PipelineBruBusyRead.sampled init env s j i t m q l b L E N0 A Path ltac:(lia) Run F Ty Op Pending).
Qed.
Theorem clear:closed=true -> PipelineBranchDelta.check env s j.
Proof.
 intros H _ (t&m&l&q&b&p&n&z&A&[O J]&Path&Op&V&W&P&Time&C&D&Ch&Diff&Ne).
 fold old i x in Op,V,D,Diff,Ne. unfold closed in H;cbv zeta in H.
 destruct (Z.eqb_spec (x mod 128) 99) as [Br|Jr].
 - rewrite !orb_true_iff in H. destruct H as [[H|H]|H].
   + apply Ne. unfold PipelineBranchDelta.accepts. rewrite Br. apply Z.eqb_eq. exact H.
   + apply Diff. apply (PipelineBranchSaturated.branch _ _ _ _ L E N0 T B t m q l A O J Path Br).
     unfold PipelineBranchSaturated.safe. apply orb_true_iff;left. apply orb_true_iff;now left.
   + apply Diff. unfold PipelineBranchConflict.same. rewrite Br.
     change (NpcDeepDecision.test (LoadHistory.funct3 x) (get q l false) (get q l true)=
         NpcDeepDecision.test (LoadHistory.funct3 x) (src false) (src true)).
     pose proof (sample t m q l false A O J Path (or_introl Br)) as U.
     pose proof (sample t m q l true A O J Path (or_introl Br)) as Y.
     change (get q l false=src false \/ get q l false=alt false) in U.
     change (get q l true=src true \/ get q l true=alt true) in Y.
     rewrite !andb_true_iff,!Bool.eqb_true_iff in H.
     destruct U as [U|U],Y as [Y|Y];rewrite U,Y;tauto.
 - destruct Op as [Bad|[Jump ->]];[contradiction|].
   pose proof (PipelineRecentValue.value _ _ _ _ L E N0 t n p z q false
     (PipelineConsumer.execute env s j t m q false A
       (or_intror (conj (or_intror (conj Jump eq_refl)) (ex_intro _ l (conj O Path)))) V)
     ltac:(lia) P Ch) as U.
   change (NpcDeepLdIqNetworks.read (fst(s q)) (tag false)=alt false) in U.
   destruct Ch as (_&_&r&f&_&_&_&Data&_).
   change (NpcDeepLdIqNetworks.read (fst(s q)) (tag false)=PipelineIntegerReplay.merged s (stamp p z) (tag false)) in Data.
   apply andb_true_iff in H as [_ H].
   rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq in H.
   destruct H as [[Eq|Adj]|Wrap].
   + destruct (PipelineBranchSaturated.raised _ _ _ _ L E N0 T B t m q l false A O J Path (or_intror (conj Jump eq_refl))) as [_ Read].
     apply D. change (get q l false=src false).
     change (get q l false=(if tag false=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (tag false))) in Read.
     rewrite Read,(proj2 (Z.eqb_neq (tag false) 0) ltac:(change (0<tag false<128) in V;lia)),U. exact Eq.
   + apply Ne. unfold PipelineBranchDelta.accepts. rewrite Jump. left. fold (ver false) (tag false) (src false). rewrite <-Data,U. exact Adj.
   + apply Ne. unfold PipelineBranchDelta.accepts. rewrite Jump. right. fold (ver false) (tag false) (src false). rewrite <-Data,U. tauto.
Qed.
End Trace.
End PipelineRecentBranch.
Module PipelineRecentBranchRisk.
Definition consumers:=PipelineImmRisk.consumers.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Theorem closed:PipelineRecentBranch.closed env s j=true -> consumers env s j.
Proof.
 intro H. assert (O:x mod 128=99 \/ x mod 128=103).
 { unfold PipelineRecentBranch.closed in H. fold i x in H.
   destruct (Z.eqb_spec (x mod 128) 99);[now left|].
   right. exact (proj1 (Z.eqb_eq _ _) (proj1 (proj1 (andb_true_iff _ _) H))). }
 unfold consumers,PipelineImmRisk.consumers;cbv zeta;fold i x.
 split;[intro K;unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in K;lia|].
 split;[intro K;exact (PipelineRecentBranch.clear _ _ _ _ L E N T K H)|].
 split;intro K;[pose proof (StqFastTypeStore.store_opcode _ K)|pose proof (StqFastTypeStore.load_opcode _ K)];lia.
Qed.
Theorem exact:consumers env s j <->
 (PipelineRecentBranch.closed env s j=false -> consumers env s j).
Proof.
 split;[auto|]. intro H. destruct (PipelineRecentBranch.closed env s j) eqn:C;[exact (closed C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineRecentBranchRisk.
