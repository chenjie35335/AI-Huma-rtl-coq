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
Module PipelineReturnGap.
Import Bus.
Definition returns x:=x=0x30200073 \/ x=0x10200073.
Definition denied old x:=
 if x=?0x30200073 then word old 235493<>3
 else word old 235493<1 \/ (word old 235493=1 /\ bitSlice (word old 235490) 22 23=1).
Lemma permit old x : PipelineReturnPermit.access old x <-> ~denied old x.
Proof.
 unfold PipelineReturnPermit.access,denied,ModePolicy.machine,ModePolicy.denied,ModePolicy.tsr,TrapLogic.mode.
 destruct (x=?0x30200073).
 - rewrite Z.eqb_eq. lia.
 - rewrite orb_false_iff,andb_false_iff,Z.ltb_ge,!Z.eqb_neq. lia.
Qed.
Lemma separate x:returns x -> ~PipelineBranch.supported x.
Proof.
 intros [->| ->] [B _];change (NpcDeepVector.legal 115) in B;unfold NpcDeepVector.legal in B;lia.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition gap:=LdEnable.trap old=false /\ returns x /\ denied old x.
Definition tail:=(returns x -> PipelineFetchReport.accepts old i=true) /\
 (~returns x -> PipelineAccess.allowed env s j).
Lemma outside:gap -> ~PipelineBranch.supported x.
Proof. intros (_&K&_). exact (separate _ K). Qed.
Lemma user_mret : LdEnable.trap old=false -> x=0x30200073 -> word old 235493=0 -> gap.
Proof.
 intros T K U. split;[exact T|]. split;[left;exact K|]. unfold denied. rewrite K,Z.eqb_refl. lia.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Lemma access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old) (K:returns x):
 PipelineAccess.allowed env s j <-> PipelineFetchReport.accepts old i=true /\ ~denied old x.
Proof.
 refine (iff_trans (iff_sym (PipelineAccess.exact _ _ _ _ L E N0 T M)) _).
 refine (iff_trans (PipelineReturnPermit.arbitration _ _ _ _ L E N T K) _).
 unfold PipelineReturnPermit.normal. fold old i x. rewrite permit. tauto.
Qed.
Lemma split_access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old):
 PipelineAccess.allowed env s j <-> ~gap /\ tail.
Proof.
 unfold gap,tail. assert (D:returns x \/ ~returns x) by (unfold returns;lia).
 destruct D as [K|K];[pose proof (access T M K)|];tauto.
Qed.
Lemma failure (M:~PipelineIrqAdmits.missed old) (G:gap):~PhysicalEvent.passes st 25.
Proof.
 intros P. destruct G as (T&K&D).
 refine (proj1 (permit old x) _ D).
 exact (proj2 (proj2 (proj1 (PipelineReturnPermit.arbitration _ _ _ _ L E N T K)
   (proj2 (PipelineAccess.port _ _ _ _ L E M) P)))).
Qed.
Lemma unchecked (G:gap):~PhysicalChecker.checked st.
Proof.
 intros C. destruct G as (T&K&D).
 refine (proj1 (permit old x) _ D).
 exact (proj2 (proj2 (proj1 (PipelineReturnPermit.arbitration _ _ _ _ L E N T K)
   (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
    (conj (PipelineStable.checker_port st 25%nat C ltac:(lia))
          (PipelineStable.checker_port st 26%nat C ltac:(lia))))))).
Qed.
End Trace.
End PipelineReturnGap.
