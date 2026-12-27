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

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineDualWitness
 HumaDutPipelineWakeFind HumaDutPipelineRegisterReference HumaDutPipelinePulseCheck
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutWbRobNonzero
 HumaDutGprIqLayout HumaDutGprIqGrant HumaDutNpcDeepIqHistory HumaDutNpcDeepRecord
 HumaDutRobDonePhysical HumaDutAddMove HumaDutStqDataVersion HumaDutLdOwnerRead
 HumaDutPipelineStoreFault HumaDutPipelineSv32Store HumaDutPipelinePulseRetire.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelinePulseLoad.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineLoadTwin HumaDutStateNextLocal HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLdIqVersion HumaDutPipelineLoadAgLatch HumaDutExLoadAgIssue
 HumaDutPipelineImpact HumaDutPipelineFiltered HumaDutPipelineLoadEqual HumaDutPipelinePulseCheck.
From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadEnSent.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelinePulseFinal HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadPfFinal HumaDutLdEnable HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadField
 HumaDutCsrIrq HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode HumaDutNpcNextIndirect.

From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutPipelineMemoryRisk HumaDutPipelineConsumerTwin HumaDutPipelineWakeEarly
 HumaDutStqFastTypeQBPaidResident HumaDutPipelineIntegerReplay HumaDutPipelineIntegerWbCross
 HumaDutStqFastHistory HumaDutWbRobCommit HumaDutArbResults HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFree HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuSpan HumaDutWbRobRetained
 HumaDutWbRobEdge HumaDutStqDataVersion HumaDutCsrPathIqOperandMap HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutArbReplay.
From Huma Require Import HumaDutPipelineDiagLoadVa HumaDutPipelineDiagLoadFault HumaDutPipelineSyncDirection
 HumaDutPipelineSyncDrive HumaDutPipelineSyncSelected HumaDutPipelineTrapDiag HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepRecords
 HumaDutCsrIrq HumaDutRobDonePhysical HumaDutStqFastTypeQNoA HumaDutPriority HumaDutSlots HumaDutPipelineDiagLoadWriter
 HumaDutPipelineTrapStepDemand HumaDutPipelineTrapBackReduced HumaDutPipelineDiagLoadRead HumaDutPipelineDiagLoadPins
 HumaDutPipelineLoadPaVa HumaDutPipelineDrobLdAge HumaDutNpcDeepLdWindow HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival HumaDutNpcDeepLdIqGuard
 HumaDutExLoadAgFinal HumaDutLdOwnerHistory HumaDutPipelineSyncOpcode HumaDutCsrPathCompletion HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineLoadPfFlags HumaDutPipelineLoadAgDecode HumaDutStqFastTypeReplay.
From Huma Require Import HumaDutPipelineRecentPair HumaDutPipelineRecentValue HumaDutPipelineDiagLoadEffective.
From Huma Require Import HumaDutPipelineDiagLoadClear HumaDutNpcNextIndirect.
Module PipelineDiagLoadRisk.
Import PipelineMemoryRisk PipelineRegisterReference PipelineWakeFind WbRobRetained PipelineRecentPair.
Lemma needed (s:nat->IFF) p k d (v:nat*Z):
 (17<=p<k)%nat -> StqFastHistory.active s p (fst v) ->
 PipelineIntegerWbCross.changed s p k (fst v) d (snd v) -> pair s v=true.
Proof.
 intros Time A C.
 destruct C as [(u&q&U&Q&Un&Held&W&W'&D&S0&D'&S1&Mid&Rest&Read&Af&Diff) [(r&Rv&H0&_&B&G) (t0&q0&_&_&(_&_&_&tail&_&Or&_)&_&_&Ne)]].
 assert (Hit:collision s p=true).
 { apply existsb_exists. exists (Z.to_nat r). split;[apply in_seq;lia|].
   unfold PipelineEpochScan.bad;cbv zeta. replace (S(S(p-2))) with p by lia.
   rewrite Z2Nat.id by lia. rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec. auto. }
 assert (Early:ArbResults.results (fst(s p)) (snd v)<>[]).
 { intro M. assert (Zero:PipelineIntegerReplay.merged s p (snd v)=0) by (unfold PipelineIntegerReplay.merged;now rewrite M).
   rewrite Zero in Or,Ne. symmetry in Or. apply Z.lor_eq_0_iff in Or. exact (Ne (eq_sym (proj1 Or))). }
 assert (Late:ArbResults.results (fst(s u)) (snd v)<>[]).
 { intro M. apply Diff. rewrite <-Af. symmetry.
   destruct (ArbResults.results (fst(s p)) (snd v)) as [|y ys] eqn:E0;[contradiction|].
   apply (PipelineIntegerReplay.first s p (fst v) (snd v) y ltac:(lia) A).
   - rewrite E0;now left.
   - intros t1 T1. destruct (Nat.lt_trichotomy t1 u) as [Z0|[->|Z0]];[apply Mid;lia|exact M|apply Rest;lia]. }
 unfold pair. rewrite (PipelineMemoryRisk.last s _ _ u (proj2 U) Late Rest),
   (PipelineMemoryRisk.last s _ u p ltac:(lia) Early Mid),(proj2 (Z.eqb_neq _ _) Diff),Hit.
 rewrite !andb_true_iff. split;[auto|].
 apply existsb_exists. exists (Z.to_nat q). split;[apply in_seq;lia|].
 rewrite Z2Nat.id by lia. rewrite (proj1 (proj2 (proj1 Held p ltac:(lia)))),Nat2Z.id. unfold paired. rewrite W,D,S0,W',D',S1. cbn [negb andb].
 rewrite andb_true_iff. split;apply forallb_forall;intros y Z0;apply in_seq in Z0.
 - destruct (proj1 Held y ltac:(lia)) as (P0&I&M).
   rewrite P0,I,Z.eqb_refl,M. reflexivity.
 - rewrite (proj2 Held y ltac:(lia)),(Un y ltac:(lia)). reflexivity.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let base:=snd (AddMove.version old j i x).
Hypothesis Y0:CsrIrq.synchronous old=true.
Hypothesis Page:word old 89888=32.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Let v:=AddMove.version old j i x.
Definition risk:=PipelineDiagLoadEffective.changed env s j /\
 PipelineRecentPair.pair s v=true /\ PipelineRecentValue.alternate s v mod 2^32<>StqDataVersion.fetch s v mod 2^32.
Lemma crossed:PipelineDiagLoadEffective.changed env s j -> PipelineRecentPair.pair s v=true /\
 PipelineTrapDiag.written env s j=Some ((PipelineRecentValue.alternate s v+NpcNextIndirect.immediate x) mod 2^32).
Proof.
 intro Changed.
 destruct Changed as (h&m&k&b&a&l&[Orig [Time0 [B0 [[Fire R] [F0 [Written [Pa D]]]]]]]&NZ0&Hit&Diff).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Orig)) as A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O. fold i x in O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (PipelineDiagLoadClear.clear _ _ _ _ L E N Y0 Page) as Fault.
 pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 fold i in Fault. unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r&p&W&Addr).
 destruct D as (Route&U&_&Tag&En&VA&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W). }
 assert (Range:0<=PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l<128) by exact (bitSlice_bounds 151 158 _).
 rewrite Index in Range. fold old i x base in Range.
 destruct Hit as (p0&z&r0&q0&[U1 [Z [StampEq StampTime]]]&Bounds&Bad&Pulse&_).
 pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S r0)))) q0)).
 pose proof (PipelineLoadBusyLaunch.earlier _ _ _ _ _ Route) as Early.
 pose proof Pa as (_&T0&Z0&_).
 change (base<>0) in NZ0. change (0<=base<128) in Range.
 pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 h m (Nat.pred a) false p0 d z Alloc ltac:(lia)
     ltac:(change (0<base<128);lia) (conj U1 Z) Pulse Diff) as Cross.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 assert (Power:DutTrace.signal (env (S p0)) reset_n_id 1 1).
 { destruct (lt_dec p0 h).
   - destruct Pulse as (_&_&_&_&_&H).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S(S p0)) L ltac:(lia))
       (proj1 (proj1 (H (S(S p0)) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E B NA Alloc (S p0) ltac:(lia)). }
 destruct (PipelineWakeFind.selected init env s (S j) h _ p0 d z L NA ltac:(lia) Power ltac:(lia) Pulse)
   as [Time1 [Hist _]].
 assert (Act:StqFastHistory.active s (stamp p0 z) (fst v)).
 { assert (Bound:(fst v<=j)%nat).
   { unfold v,AddMove.version. destruct (_=?0);[apply Nat.le_refl|apply StqDataVersion.bounded]. }
   intros r1 G. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ r1 P ltac:(lia))).
   destruct (le_dec r1 h).
   - exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S r1) L ltac:(lia)) (proj1 (proj1 (Hist ltac:(lia) (S r1) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E B NA Alloc r1 ltac:(lia)). }
 pose proof (needed s (stamp p0 z) (Nat.pred a) d v ltac:(lia) Act Cross) as Pair0.
 split;[exact Pair0|].
 pose proof (PipelineRecentValue.sampled s v (stamp p0 z) (Nat.pred a) d ltac:(lia) Act Cross Pair0) as Alt.
 pose proof (prefix _ _ _ _ k P ltac:(lia)) as Lk.
 destruct (PipelineDiagLoadRead.read _ _ _ _ b n Lk B0 F0 R) as (Q&_&_&Data).
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as Imm.
 change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 pose proof (PipelineLoadEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as G.
 assert (On:PipelineLoadPrfMux.enable (fst(s(Nat.pred a))) l=1) by exact (eq_trans En G).
 rewrite Written,PipelineDiagLoadWriter.port by exact B0.
 rewrite Data,(PipelineLoadPaVa.retained _ _ _ _ _ _ _ Lk Q Pa),VA,Imm,<-Y.
 rewrite (PipelineLoadPrfMux.source _ _ _ _ _ (prefix _ _ _ _ (Nat.pred a) P ltac:(lia)) U).
 unfold PipelineLoadPrfMux.value_of,PipelineLoadAgSent.imm.
 rewrite Index,On. fold base. rewrite (proj2 (Z.eqb_neq _ _) NZ0),Z.add_mod_idemp_r by lia.
 rewrite <-Alt. reflexivity.
Qed.
Lemma inject (a b:Z): Some a=Some b -> a=b. Proof. intros [=];assumption. Qed.
Theorem exact:PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) <-> ~risk.
Proof.
 assert (Eq:PipelineDataEffective.address env s j=(operand+NpcNextIndirect.immediate x) mod 2^32).
 { unfold PipelineDataEffective.address. fold old i x. now rewrite K. }
 split.
 - intros W (Ch&_&Diff). destruct (crossed Ch) as [_ A]. rewrite W,Eq in A. pose proof (inject _ _ A) as Z.
   apply Diff. apply (proj1 (PipelineLoadBase.cancel (PipelineRecentValue.alternate s v) operand (NpcNextIndirect.immediate x) (2^32) ltac:(lia))). now symmetry.
 - intros No.
   destruct (PipelineTrapDiag.written env s j) as [u|] eqn:W.
   + destruct (Z.eq_dec u (PipelineDataEffective.address env s j)) as [->|Ne];[reflexivity|].
     rewrite <-W. apply (PipelineDiagLoadEffective.written _ _ _ _ L E N0 Y0 Page K).
     intro Ch. destruct (crossed Ch) as [Pair0 A]. rewrite W in A. pose proof (inject _ _ A) as V0.
     apply No. split;[exact Ch|]. split;[exact Pair0|].
     intro Same. apply Ne. rewrite Eq,V0. apply (proj2 (PipelineLoadBase.cancel (PipelineRecentValue.alternate s v) operand (NpcNextIndirect.immediate x) (2^32) ltac:(lia))). exact Same.
   + rewrite <-W. apply (PipelineDiagLoadEffective.written _ _ _ _ L E N0 Y0 Page K).
     intro Ch. destruct (crossed Ch) as [_ A]. congruence.
Qed.
Theorem written:~risk -> PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j).
Proof. exact (proj2 exact). Qed.
End Report.
End PipelineDiagLoadRisk.
