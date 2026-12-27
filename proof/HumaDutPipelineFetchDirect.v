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
Module PipelineFetchDirect.
Import Bus.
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
Let accepted:=PipelineFetchReport.accepts old i=true.
Definition fetch:=if enabled then accepted /\ PipelineFetchExact.report old i else True.
Definition body (sp lp:Prop):=
 CsrPathRequest.candidate x=false -> ~PipelinePrivGap.control x -> ~PipelineReturnGap.returns x ->
 GprPositiveLookup.encoding x \/ (store /\ PipelineAccess.aligned env s j /\ sp) \/
 (load /\ PipelineAccess.aligned env s j /\ lp) \/
 (x mod 128=15 /\ (LoadHistory.key x=15 \/ LoadHistory.key x=4111)).
Definition operations (sp lp:Prop):= ~branch -> body sp lp.
Definition data:=if direct then operations True True
 else operations (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true) /\
    (store \/ load -> PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Definition tail (base32:Prop):=
 if LdEnable.trap old then True else
 fetch /\ (branch -> ~base32 -> PipelineBranchLow.aligned env s j) /\ data.
Lemma plain (B:~branch) (C:CsrPathRequest.candidate x=false)
 (P:~PipelinePrivGap.control x) (R:~PipelineReturnGap.returns x):
 PipelineAccess.allowed env s j <->
 accepted /\ body (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true).
Proof.
 unfold PipelineAccess.allowed,body. fold old i x branch store load accepted.
 apply and_iff_compat_l. unfold PipelinePrivGap.control in P. unfold PipelineReturnGap.returns in R.
 rewrite C. split.
 - intros [H|[[H _]|[H|[H|[[H _]|[H|[[H _]|[[H _]|[H _]]]]]]]]] _ _ _;
     try discriminate;try tauto.
 - intro H. destruct (H eq_refl P R) as [D|[D|[D|D]]];tauto.
Qed.
Lemma system (B:~branch):PipelineCsrKnown.tail env s j <->
 accepted /\ body (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true).
Proof.
 unfold PipelineCsrKnown.tail,PipelinePrivGap.tail,PipelineReturnGap.tail. fold old i x accepted.
 destruct (CsrPathRequest.candidate x) eqn:C.
 - unfold body. rewrite C. intuition discriminate.
 - assert (Q:PipelinePrivGap.control x \/ ~PipelinePrivGap.control x) by (unfold PipelinePrivGap.control;lia).
   assert (U:PipelineReturnGap.returns x \/ ~PipelineReturnGap.returns x) by (unfold PipelineReturnGap.returns;lia).
   destruct Q as [P|P].
   + assert (V:body (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true))
       by (intros _ Z;contradiction). tauto.
   + destruct U as [R|R].
     * assert (V:body (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true))
         by (intros _ _ Z;contradiction). tauto.
     * rewrite (plain B C P R). tauto.
Qed.
Lemma instruction:fetch <-> accepted /\ (enabled=true -> PipelineFetchExact.report old i).
Proof.
 unfold fetch. destruct enabled eqn:E;[tauto|].
 assert (A:accepted) by (unfold accepted,PipelineFetchReport.accepts;fold enabled;rewrite E;reflexivity).
 intuition discriminate.
Qed.
Lemma memory:data <->
 operations (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true) /\
 (PipelineTranslation.memory env s j -> direct=false ->
 PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Proof.
 unfold data,PipelineTranslation.memory. fold i x store load.
 destruct direct eqn:D.
 - unfold PipelineSv32Store.permit,PipelineSv32Load.permit. fold direct. rewrite D.
   unfold operations,body. intuition discriminate.
 - tauto.
Qed.


Lemma branch_decide:branch \/ ~branch.
Proof.
 unfold branch,PipelineBranch.supported,NpcDeepVector.legal,NpcDeepRob.valid.
 generalize (NpcDeepRaw.classify (x mod 128)) (LoadHistory.funct3 x) (x mod 128). intros. lia.
Qed.
Definition raw (base32:Prop):=
 if CsrIrq.taken old then True else if CsrIrq.synchronous old then True else
 ((branch -> accepted /\ (~base32 -> PipelineBranchLow.aligned env s j)) /\
    (~branch -> PipelineCsrKnown.tail env s j)) /\ PipelineTranslation.records env s j.
Theorem exact base32:
 (raw base32 <-> tail base32).
Proof.
 unfold raw,tail,LdEnable.trap.
 destruct (CsrIrq.taken old) eqn:Q;[reflexivity|].
 destruct (CsrIrq.synchronous old) eqn:R;[reflexivity|].
 cbn [orb]. rewrite instruction,memory.
 unfold PipelineTranslation.records,operations. fold old i enabled direct.
 destruct branch_decide as [B|B];[tauto|rewrite (system B);tauto].
Qed.
Lemma machine:word old 235493=3 -> fetch.
Proof. intro M. unfold fetch,enabled,PtwLineRecords.enabled. rewrite M,andb_false_r. exact I. Qed.
Lemma bare base32:PipelineWalk.bare old -> LdEnable.trap old=false ->
 (tail base32 <-> (branch -> ~base32 -> PipelineBranchLow.aligned env s j) /\ operations True True).
Proof.
 intros A T. unfold tail,fetch,data,enabled,PtwLineRecords.enabled. rewrite T.
 assert (D:direct=true) by exact (PipelineDirect.data_bare s j A).
 unfold PipelineWalk.bare in A. rewrite A,D. cbn [andb]. tauto.
Qed.
Lemma machine_tail base32:word old 235493=3 -> LdEnable.trap old=false ->
 (tail base32 <-> (branch -> ~base32 -> PipelineBranchLow.aligned env s j) /\ data).
Proof. intros M T. unfold tail. rewrite T. pose proof (machine M). tauto. Qed.
Lemma machine_data:word old 235493=3 -> bitSlice (word old 235490) 17 18<>1 ->
 (data <-> operations True True).
Proof.
 intros M R. unfold data. assert (D:direct=true).
 { unfold direct,StqStaMode.direct. apply orb_true_iff. left.
   change ((if bitSlice (word old 235490) 17 18=?1 then bitSlice (word old 235490) 11 13 else word old 235493)=?3=true).
   rewrite (proj2 (Z.eqb_neq _ _) R),M. reflexivity. }
 rewrite D. reflexivity.
Qed.
End Trace.

End PipelineFetchDirect.
