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
From Huma Require Import HumaDutPipelineFetchDirect.
Module PipelineMemoryGap.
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
 GprPositiveLookup.encoding x \/ (store /\ sp) \/
 (load /\ lp) \/
 (x mod 128=15 /\ (LoadHistory.key x=15 \/ LoadHistory.key x=4111)).
Definition operations (sp lp:Prop):= ~branch -> body sp lp.
Definition data:=if direct then operations True True
 else operations (PipelineSv32Store.permit old i=true) (PipelineSv32Load.permit old i=true) /\
    (store \/ load -> PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Definition tail (base32:Prop):=
 if LdEnable.trap old then True else
 fetch /\ (branch -> ~base32 -> PipelineBranchLow.aligned env s j) /\ data.
Definition gap:=LdEnable.trap old=false /\ (store \/ load) /\ ~PipelineAccess.aligned env s j.
Lemma weaken sp lp:PipelineFetchDirect.operations env s j sp lp -> operations sp lp.
Proof.
 intros H B C P R. destruct (H B C P R) as [A|[(S&_&D)|[(L&_&D)|F]]].
 - left;exact A.
 - right;left;exact (conj S D).
 - right;right;left;exact (conj L D).
 - right;right;right;exact F.
Qed.
Lemma restore sp lp:LdEnable.trap old=false -> ~gap ->
 operations sp lp -> PipelineFetchDirect.operations env s j sp lp.
Proof.
 intros T G H B C P R.
 assert (A:store \/ load -> PipelineAccess.aligned env s j).
 { intro M. unfold PipelineAccess.aligned. cbv zeta. split;intro W.
   - destruct (Z.eq_dec (PipelineDataEffective.address env s j mod 4) 0);[assumption|].
     exfalso. apply G. split;[exact T|]. split;[exact M|]. intros [D _]. exact (n (D W)).
   - destruct (Z.eq_dec (PipelineDataEffective.address env s j mod 2) 0);[assumption|].
     exfalso. apply G. split;[exact T|]. split;[exact M|]. intros [_ D]. exact (n (D W)). }
 destruct (H B C P R) as [U|[[S D]|[[L D]|F]]].
 - left;exact U.
 - right;left;exact (conj S (conj (A (or_introl S)) D)).
 - right;right;left;exact (conj L (conj (A (or_intror L)) D)).
 - right;right;right;exact F.
Qed.
Lemma forward base:PipelineFetchDirect.tail env s j base -> tail base.
Proof.
 unfold PipelineFetchDirect.tail,tail,PipelineFetchDirect.data,data. fold old direct.
 destruct (LdEnable.trap old);[auto|]. intros (F&B&D). split;[exact F|]. split;[exact B|].
 destruct direct;[exact (weaken _ _ D)|exact (conj (weaken _ _ (proj1 D)) (proj2 D))].
Qed.
Lemma backward base:~gap -> tail base -> PipelineFetchDirect.tail env s j base.
Proof.
 intro G. unfold PipelineFetchDirect.tail,tail,PipelineFetchDirect.data,data. fold old direct.
 destruct (LdEnable.trap old) eqn:T;[auto|]. intros (F&B&D). split;[exact F|]. split;[exact B|].
 destruct direct;[exact (restore _ _ T G D)|exact (conj (restore _ _ T G (proj1 D)) (proj2 D))].
Qed.
End Trace.
End PipelineMemoryGap.
