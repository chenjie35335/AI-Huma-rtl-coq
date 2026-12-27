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
Module PipelineBranchSaturated.
Import PipelineWakeFind PipelineDualDecide WbRobNonzero PipelineRegisterReference Bus.
Import PipelineIntegerRaised PipelineIntegerGrowth.

Definition compare f u v r t :=
 if (f=?0) || (f=?1) then ((r=?0) && (0<?v)) || ((t=?0) && (0<?u))
 else if (f=?4) || (f=?5) then ((r=?0) && (2^31<=?v)) || ((t=?0) && (2^31<=?u)) ||
   ((u=?2^32-1) && (2^31<=?v))
 else (t=?0) || ((r=?0) && (0<?v)) || (u=?2^32-1).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ver b:=version old j i x b.
Let src b:=StqDataVersion.fetch s (ver b).
Let tag b:=snd (ver b).
Let get q l b:=PipelineBranchPorts.value (fst(s q)) l b.
Definition fixed b:=(tag b=?0) || (src b=?2^32-1).
Definition safe:=
 ((tag false=?tag true) && (src false=?src true)) ||
 (fixed false && fixed true) ||
 compare (LoadHistory.funct3 x) (src false) (src true) (tag false) (tag true).
Definition closed:=
 if x mod 128=?99 then (NpcNextImm.immediate x mod 2^32=?4) || safe else
 (x mod 128=?103) && (fixed false ||
 ((src false=?2^32-2) && ((src false+NpcNextImm.immediate x) mod 2=?0))).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis B:PipelineBranch.supported x.
Lemma raised t m q l b:
 allocated_lane s j (RobPhysical.index old i) t m ->
 NpcDeepRecord.source s j old i (S q) l -> (S q<j)%nat ->
 NpcDeepIqHistory.path s t m q l ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 up (get q l b) (src b) /\
 get q l b=(if tag b=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (tag b)).
Proof.
 intros A O J Path Op.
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
 destruct Phys as [V Read]. split;[|exact Read].
 assert (Range:0<=get q l b<2^32).
 { destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [d H].
   destruct b,l.
   - exact (proj1 (PhysicalPc.get _ _ H 330864 32 650 824 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 330912 32 650 823 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 332099 32 650 806 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 332184 32 650 805 ltac:(vm_compute;auto))). }
 destruct (Z.eq_dec (get q l b) (src b)) as [Eq|Ne].
 { rewrite <-Eq. split;[apply Z.lor_diag|lia]. }
 assert (Grow:Z.lor (get q l b) (src b)=get q l b).
 { destruct (Z.eq_dec (Z.lor (get q l b) (src b)) (get q l b)) as [Yes|No];[exact Yes|].
   exfalso. apply Ne.
   assert (Pending:0<tag b<128 -> PipelineStoreBoth.pending env s t (tag b) q).
   { intros R p n z W Pulse Time. exfalso. apply No.
     rewrite (proj2 (Z.eqb_neq (tag b) 0) ltac:(lia)) in Read. rewrite Read in Ne |- *.
     pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 t m q b p n z A ltac:(destruct Path as (a&h&[W0 _]&_);lia) R W Pulse Ne) as Ch.
     pose proof (PipelineIntegerWbBits.grows s (stamp p z) q n (ver b) ltac:(change (tag b<>0);lia) Ch) as Or.
     destruct Ch as (_&_&r&f&_&_&_&Data&_). fold old i x in Data. fold (ver b) (tag b) in Data.
     rewrite Data. exact Or. }
   unfold tag,src,ver,x in Pending,Op |- *. rewrite Z in Pending,Op |- *.
   exact (PipelineBruBusyRead.sampled init env s j i t m q l b L E N0 A Path ltac:(lia) Run F Ty Op Pending). }
 pose proof (PipelineBranchDelta.increasing _ _ Range Ne Grow).
 split;[exact Grow|lia].
Qed.
Lemma tests f a b u v r t:up a u -> up b v ->
 (r=0 -> a=0 /\ u=0) -> (t=0 -> b=0 /\ v=0) ->
 compare f u v r t=true ->
 NpcDeepDecision.test f a b=NpcDeepDecision.test f u v.
Proof.
 intros (_&U&X) (_&V&Y) R W.
 unfold compare,NpcDeepDecision.test. destruct ((f=?0) || (f=?1)).
 - rewrite orb_true_iff,!andb_true_iff,!Z.eqb_eq,!Z.ltb_lt.
   intro H. destruct (Z.eqb_spec a b),(Z.eqb_spec u v);try reflexivity;exfalso;lia.
 - destruct ((f=?4) || (f=?5)).
   + rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq,!Z.leb_le.
     intro H. rewrite !signed by lia.
     repeat match goal with |- context [if ?d <? ?n then _ else _] => destruct (Z.ltb_spec d n) end;
       repeat match goal with |- context [?d <? ?n] => destruct (Z.ltb_spec d n) end;try reflexivity;exfalso;lia.
   + rewrite !orb_true_iff,andb_true_iff,!Z.eqb_eq,Z.ltb_lt.
     intro H. destruct (Z.ltb_spec a b),(Z.ltb_spec u v);try reflexivity;exfalso;lia.
Qed.
Lemma zero q l b:
 get q l b=(if tag b=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (tag b)) ->
 tag b=0 -> get q l b=0 /\ src b=0.
Proof.
 intros R Z. rewrite R,Z. unfold src,StqDataVersion.fetch. unfold tag in Z. rewrite Z. split;reflexivity.
Qed.
Lemma holds q l b:up (get q l b) (src b) ->
 get q l b=(if tag b=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (tag b)) ->
 fixed b=true -> get q l b=src b.
Proof.
 intros (_&U&X) R. unfold fixed. rewrite orb_true_iff,!Z.eqb_eq.
 intros [Z|M];[destruct (zero q l b R Z)|];lia.
Qed.
Lemma branch t m q l:
 allocated_lane s j (RobPhysical.index old i) t m ->
 NpcDeepRecord.source s j old i (S q) l -> (S q<j)%nat ->
 NpcDeepIqHistory.path s t m q l -> x mod 128=99 -> safe=true ->
 PipelineBranchConflict.same s j i x q l.
Proof.
 intros A O J G Op H.
 destruct (raised t m q l false A O J G (or_introl Op)) as [U R].
 destruct (raised t m q l true A O J G (or_introl Op)) as [V W].
 unfold PipelineBranchConflict.same. rewrite Op.
 change (NpcDeepDecision.test (LoadHistory.funct3 x) (get q l false) (get q l true)=
         NpcDeepDecision.test (LoadHistory.funct3 x) (src false) (src true)).
 unfold safe in H. rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq in H.
 destruct H as [[[Z S0]|[F K]]|H].
 - rewrite R,W,Z,S0. unfold NpcDeepDecision.test. destruct (_ || _);[now rewrite !Z.eqb_refl|].
   destruct (_ || _);now rewrite !Z.ltb_irrefl.
 - now rewrite (holds _ _ _ U R F),(holds _ _ _ V W K).
 - exact (tests _ _ _ _ _ _ _ U V (zero _ _ _ R) (zero _ _ _ W) H).
Qed.
Theorem clear:closed=true -> PipelineBranchDelta.check env s j.
Proof.
 intros H _ (t&m&l&q&b&p&n&z&A&[O J]&Path&Op&V&W&P&Time&C&D&Ch&Diff&Ne).
 fold old i x in Op,V,D,Diff,Ne.
 unfold closed in H. destruct (Z.eqb_spec (x mod 128) 99) as [Br|Jr].
 - apply orb_true_iff in H as [H|H].
   + apply Ne. unfold PipelineBranchDelta.accepts. rewrite Br. apply Z.eqb_eq. exact H.
   + exact (Diff (branch t m q l A O J Path Br H)).
 - destruct Op as [Bad|[Jump ->]];[contradiction|].
   destruct (raised t m q l false A O J Path (or_intror (conj Jump eq_refl))) as [U R].
   apply andb_true_iff in H as [_ H]. apply orb_true_iff in H as [H|H].
   + exact (D (holds _ _ _ U R H)).
   + rewrite andb_true_iff,!Z.eqb_eq in H. apply Ne.
     unfold PipelineBranchDelta.accepts. rewrite Jump.
     assert (Eq:get q l false=PipelineIntegerReplay.merged s (stamp p z) (tag false)).
     { destruct Ch as (_&_&r&f&_&_&_&Data&_).
       rewrite R,(proj2 (Z.eqb_neq (tag false) 0) ltac:(change (0<tag false<128) in V;lia)).
       exact Data. }
     change (get q l false<>src false) in D. destruct U as (_&Bound&Range).
     left. change (PipelineIntegerReplay.merged s (stamp p z) (tag false)=src false+1 /\
       (src false+NpcNextImm.immediate x) mod 2=0).
     rewrite <-Eq. split;[lia|exact (proj2 H)].
Qed.
End Trace.
End PipelineBranchSaturated.
Module PipelineBranchRisk.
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
Theorem closed:PipelineBranchSaturated.closed env s j=true -> consumers env s j.
Proof.
 intro H. assert (O:x mod 128=99 \/ x mod 128=103).
 { unfold PipelineBranchSaturated.closed in H. fold i x in H.
   destruct (Z.eqb_spec (x mod 128) 99);[now left|].
   right. exact (proj1 (Z.eqb_eq _ _) (proj1 (proj1 (andb_true_iff _ _) H))). }
 unfold consumers,PipelineImmRisk.consumers;cbv zeta;fold i x.
 split;[intro K;unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in K;lia|].
 split;[intro K;exact (PipelineBranchSaturated.clear _ _ _ _ L E N T K H)|].
 split;intro K;[pose proof (StqFastTypeStore.store_opcode _ K)|pose proof (StqFastTypeStore.load_opcode _ K)];lia.
Qed.
Theorem exact:consumers env s j <->
 (PipelineBranchSaturated.closed env s j=false -> consumers env s j).
Proof.
 split;[auto|]. intro H. destruct (PipelineBranchSaturated.closed env s j) eqn:C;[exact (closed C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineBranchRisk.
