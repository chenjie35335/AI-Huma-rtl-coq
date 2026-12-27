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
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable
 HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential
 HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe
 HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport
 HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired
 HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage
 HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords
 HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact
 HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary
 HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutPipelineSv32Load
 HumaDutPipelineBruBusyFault HumaDutKnownMismatch HumaDutPipelineLoadFlushBank
 HumaDutPipelineTrapEvent HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent
 HumaDutPipelineIntegerBundle HumaDutPipelineConsumer HumaDutPipelineDualWitness
 HumaDutPipelineDirect HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineDualChecker
 HumaDutPipelineStoreSplit HumaDutPipelineLoadField HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutPipelineFiltered HumaDutPipelineLoadBundle HumaDutPipelineStoreBundle HumaDutPipelineBranchRecords HumaDutIrqExact HumaDutPipelineIrqAdmits.
From Huma Require Import HumaDutPipelineRegularBundle HumaDutPipelineLoadCsr HumaDutPipelineSeipContinuous.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutEffects HumaDutPriority HumaDutReadTrace HumaDutLoadDecode
  HumaDutLoadFetch HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0
  HumaDutFence HumaDutWalkTrace HumaDutWalkPorts HumaDutEdgeRetire HumaDutRetire.
Import WalkPorts.
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutPipelineWidth HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk HumaDutPipelineWalkReport.
From Huma Require Import HumaDutPipelineLoadAccess HumaDutPipelineZicsrPermit HumaDutPipelineReturnPermit HumaDutPipelineWfiPermit HumaDutPipelineSfencePermit HumaDutPipelineFenceExact HumaDutCsrPathRequest HumaDutFenceNextFetch HumaDutPipelineDomain HumaDutPipelineSystemExclude HumaDutPipelineSystemGates.
From Huma Require Import HumaDutPipelineDataEffective HumaDutPipelineWalkRequest HumaDutLdStep HumaDutFaultFetch HumaDutReadRoute HumaDutLoadAddress.
From Huma Require Import HumaDutPipelineBranchBefore.
From Huma Require Import HumaDutPipelineBranchLow.
From Huma Require Import HumaDutPipelineAccess HumaDutModePolicy HumaDutTrapLogic HumaDutNpcDeepVector.
From Huma Require Import HumaDutPipelineStable HumaDutPipelineTrapEvent HumaDutChecker.
From Huma Require Import HumaDutPipelineReturnGap HumaDutPipelineWfiGate HumaDutPipelineSfenceGates.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelinePrivGap HumaDutPipelineSeipKnownBus HumaDutCsrPathAccess
 HumaDutFenceNextDenied HumaDutCsrPathLookup HumaDutCsrPathPermit HumaDutCsrPathField HumaDutPipelineSeipRoute.
From Huma Require Import HumaDutPipelineCsrPrivilege HumaDutPipelineIllegalTrace HumaDutPipelineIllegalEdge.
From Huma Require Import HumaDutPipelineCsrKnown HumaDutPipelineTranslation HumaDutPipelineFetchExact
 HumaDutPipelineDataExact HumaDutPtwNextLineRecords HumaDutStqStaMode HumaDutPipelineWalk.
From Huma Require Import HumaDutNpcDeepRaw HumaDutNpcDeepRob.
From Huma Require Import HumaDutPipelineFetchDirect HumaDutPipelineMemoryGap HumaDutStqFastTypeStore.
Module PipelineEncodingGap.
Import Bus.
Definition major x:=In (x mod 128) [3;15;19;23;35;51;55;99;103;111;115].
Lemma outside_store x:GprPositiveLookup.encoding x -> x mod 128<>35 /\ x mod 128<>3 /\ major x.
Proof.
 unfold GprPositiveLookup.encoding,GprPositiveLookup.legal,major. cbn [In]. lia.
Qed.
Section Trace.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let enabled:=PtwLineRecords.enabled old.
Let direct:=StqStaMode.direct old.
Let branch:=PipelineBranch.supported x.
Let load:=LoadHistory.loads (LoadHistory.key x)=true.
Let store:=StqProtocol.stores (LoadHistory.key x)=true.

Let fence:=x mod 128=15 /\ (LoadHistory.key x=15 \/ LoadHistory.key x=4111).
Let alu_op:=GprPositiveLookup.encoding x.
Let other:=branch \/ CsrPathRequest.candidate x=true \/ PipelinePrivGap.control x \/ PipelineReturnGap.returns x.
Let syntax:=alu_op \/ store \/ load \/ fence.
Definition malformed:=major x /\ ~other /\ ~syntax.
Definition gap:=LdEnable.trap old=false /\ malformed.
Definition operations (sp lp:Prop):=major x /\ (store -> sp) /\ (load -> lp).
Definition data:=if direct then major x
 else operations (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true) /\
    (store \/ load -> PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Definition tail (base32:Prop):=
 if LdEnable.trap old then True else
 PipelineFetchDirect.fetch env s j /\ (branch -> ~base32 -> PipelineBranchLow.aligned env s j) /\ data.
Lemma other_decide:other \/ ~other.
Proof.
 unfold other. destruct (PipelineFetchDirect.branch_decide env s j) as [B|B];fold i x branch in B;[tauto|].
 destruct (CsrPathRequest.candidate x);[tauto|].
 assert (D:PipelinePrivGap.control x \/ ~PipelinePrivGap.control x) by (unfold PipelinePrivGap.control;lia).
 assert (F:PipelineReturnGap.returns x \/ ~PipelineReturnGap.returns x) by (unfold PipelineReturnGap.returns;lia).
 intuition discriminate.
Qed.
Lemma syntax_decide:syntax \/ ~syntax.
Proof.
 assert (A:alu_op \/ ~alu_op) by (unfold alu_op,GprPositiveLookup.encoding,GprPositiveLookup.legal;lia).
 assert (F:fence \/ ~fence) by (unfold fence;lia).
 unfold syntax,store,load. destruct (StqProtocol.stores _), (LoadHistory.loads _);intuition discriminate.
Qed.
Lemma nondata:other -> major x /\ ~store /\ ~load.
Proof.
 intro H. assert (K:NpcDeepVector.legal (x mod 128) \/ x mod 128=115).
 { destruct H as [[A _]|[A|[A|[A|A]]]];[left;exact A| |right;exact (PipelinePrivGap.opcode _ A)|rewrite A;right;reflexivity|rewrite A;right;reflexivity].
   right. destruct (Z.eq_dec (x mod 128) 115);[assumption|]. rewrite (PipelineSeipRoute.opcode _ n) in A. discriminate. }
 unfold NpcDeepVector.legal in K. unfold major. cbn [In]. split;[lia|].
 split;intro D;[apply StqFastTypeStore.store_opcode in D|apply StqFastTypeStore.load_opcode in D];lia.
Qed.
Lemma normal sp lp:~other -> PipelineMemoryGap.operations env s j sp lp ->
 alu_op \/ (store /\ sp) \/ (load /\ lp) \/ fence.
Proof.
 intros H K. apply K;fold i x branch;unfold other in H;try tauto.
 destruct (CsrPathRequest.candidate x);[tauto|reflexivity].
Qed.
Lemma equivalence sp lp:PipelineMemoryGap.operations env s j sp lp <-> ~malformed /\ operations sp lp.
Proof.
 pose proof (StqFastTypeStore.load_opcode x) as L. fold load in L.
 pose proof (StqFastTypeStore.store_opcode x) as S0. fold store in S0.
 split.
 - intro A. split.
   + intros (_&D&V). apply V. unfold syntax. pose proof (normal _ _ D A). tauto.
   + destruct other_decide as [D|D].
     * destruct (nondata D) as (K&B&C). unfold operations. tauto.
     * unfold operations. destruct (normal _ _ D A) as [E|[[E V]|[[E V]|[E _]]]].
       -- pose proof (outside_store _ E) as (O1&O2&K). split;[exact K|]. split;intro H;exfalso;[exact (O1 (S0 H))|exact (O2 (L H))].
       -- specialize (S0 E). unfold major. cbn [In]. split;[lia|]. split;[auto|intros H;specialize (L H);exfalso;lia].
       -- specialize (L E). unfold major. cbn [In]. split;[lia|]. split;[intros H;specialize (S0 H);exfalso;lia|auto].
       -- unfold major. cbn [In]. split;[lia|]. split;intros H;exfalso;[specialize (S0 H)|specialize (L H)];lia.
 - intros (D&K&B&C) R W P Q. fold i x branch in R,W,P,Q.
   assert (O:~other) by (unfold other;intuition congruence).
   destruct syntax_decide as [V|V];[|exfalso;exact (D (conj K (conj O V)))].
   destruct V as [H|[H|[H|H]]];[left;exact H|right;left;exact (conj H (B H))|right;right;left;exact (conj H (C H))|right;right;right;exact H].
Qed.


Lemma data_exact:PipelineMemoryGap.data env s j <-> ~malformed /\ data.
Proof.
 unfold PipelineMemoryGap.data,data. fold old i x direct store load.
 destruct direct;rewrite equivalence.
 - unfold operations. tauto.
 - tauto.
Qed.
Theorem exact base:PipelineMemoryGap.tail env s j base <-> ~gap /\ tail base.
Proof.
 unfold PipelineMemoryGap.tail,tail,gap. fold old i x branch.
 destruct (LdEnable.trap old);[intuition discriminate|rewrite data_exact;tauto].
Qed.
Lemma forward base:PipelineMemoryGap.tail env s j base -> tail base.
Proof. intro H. exact (proj2 (proj1 (exact base) H)). Qed.
Lemma backward base:~gap -> tail base -> PipelineMemoryGap.tail env s j base.
Proof. intros G T. exact (proj2 (exact base) (conj G T)). Qed.
Lemma integer_case (T:LdEnable.trap old=false) (A:x mod 128=19 \/ x mod 128=51):
 gap <-> ~GprPositiveLookup.encoding x.
Proof.
 split;[intros (_&_&_&D) V;apply D;left;exact V|]. intro V. split;[exact T|].
 split;[unfold major;cbn [In];lia|]. split.
 - intro D.
   destruct D as [[B _]|[B|[B|[B|B]]]].
   + unfold NpcDeepVector.legal in B. lia.
   + rewrite (PipelineSeipRoute.opcode x ltac:(lia)) in B. discriminate.
   + pose proof (PipelinePrivGap.opcode _ B). lia.
   + rewrite B in A. change (115=19 \/ 115=51) in A. lia.
   + rewrite B in A. change (115=19 \/ 115=51) in A. lia.
 - intros [H|[H|[H|[H _]]]];[exact (V H)|apply StqFastTypeStore.store_opcode in H|apply StqFastTypeStore.load_opcode in H|];lia.
Qed.
End Trace.
Section Failure.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma denied (G:gap env s j):~CsrIrq.arbitration old st.
Proof.
 intro A. destruct G as (T&K&D&H).
 assert (M:~PipelineIrqAdmits.missed old) by exact
   (proj1 (PipelineIrqAdmits.exact _) (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A))).
 pose proof (proj1 (PipelineAccess.exact _ _ _ _ L E N T M) A) as P.
 destruct P as [_ [V|[[V _]|[[V _]|[[V _]|[[V _]|[V|[[V _]|[[V _]|[V _]]]]]]]]]].
 - apply H;left;exact V.
 - apply D;left;exact V.
 - apply H;right;left;exact V.
 - apply H;right;right;left;exact V.
 - apply D;right;left;exact V.
 - apply H;right;right;right;exact V.
 - apply D;right;right;left;right;exact V.
 - apply D;right;right;right;exact V.
 - apply D;right;right;left;left;exact V.
Qed.
Lemma failure (M:~PipelineIrqAdmits.missed old) (G:gap env s j):~PhysicalEvent.passes st 25.
Proof. intro P. exact (denied G (proj2 (PipelineAccess.port _ _ _ _ L E M) P)). Qed.
Lemma unchecked (G:gap env s j):~PhysicalChecker.checked st.
Proof.
 intro C. exact (denied G (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
    (conj (PipelineStable.checker_port st 25%nat C ltac:(lia))
          (PipelineStable.checker_port st 26%nat C ltac:(lia))))).
Qed.
End Failure.
End PipelineEncodingGap.
