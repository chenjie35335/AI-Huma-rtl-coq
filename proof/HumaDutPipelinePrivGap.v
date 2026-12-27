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
Module PipelinePrivGap.
Import Bus.
Definition control x:=x=0x10500073 \/ FenceFetch.sf_key x=0x12000073.
Definition denied old x:=
 let mode:=word old 235493 in let status:=word old 235490 in
 if x=?0x10500073 then (mode<3 /\ bitSlice status 21 22=1) \/ mode=0
 else mode<1 \/ (mode=1 /\ bitSlice status 20 21=1).
Lemma wfi old : PipelineWfiPermit.access old <-> ~denied old 0x10500073.
Proof.
 unfold PipelineWfiPermit.access,PipelineWfiGate.denied,TrapLogic.mode,denied. rewrite Z.eqb_refl.
 rewrite orb_false_iff,andb_false_iff,Z.ltb_ge,!Z.eqb_neq. lia.
Qed.
Lemma sf old x : FenceFetch.sf_key x=0x12000073 ->
 (PipelineSfencePermit.access old <-> ~denied old x).
Proof.
 intro K. assert (D:(x=?0x10500073)=false) by (apply Z.eqb_neq;intros ->;discriminate).
 unfold PipelineSfencePermit.access,FenceFetch.permitted,TrapLogic.mode,denied. rewrite D.
 rewrite negb_true_iff,orb_false_iff,andb_false_iff,Z.ltb_ge,!Z.eqb_neq. lia.
Qed.
Lemma separate x:control x -> ~PipelineReturnGap.returns x.
Proof.
 intros K [A|A]; rewrite A in K; destruct K as [K|K];discriminate.
Qed.
Lemma opcode x:control x -> x mod 128=115.
Proof.
 intros [->|K];[reflexivity|].
 pose proof (proj1 (PipelineSfenceGates.fields _ K)) as B.
 rewrite bitSlice_alt in B by lia. unfold bitSlice' in B. change (x / 1 mod 32768=115) in B. rewrite Z.div_1_r in B.
 pose proof (Z.div_mod x 32768 ltac:(lia)) as E. rewrite B in E.
 replace x with (115+x/32768*256*128) at 1 by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition gap:=LdEnable.trap old=false /\ control x /\ denied old x.
Definition tail:=(control x -> PipelineFetchReport.accepts old i=true) /\
 (~control x -> PipelineReturnGap.tail env s j).
Lemma outside:gap -> ~PipelineBranch.supported x.
Proof.
 intros (_&K&_) [B _]. rewrite (opcode _ K) in B. unfold NpcDeepVector.legal in B;lia.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Lemma arbitration (T:LdEnable.trap old=false) (K:control x):
 CsrIrq.arbitration old st <->
 ~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ ~denied old x.
Proof.
 destruct K as [K|K].
 - refine (iff_trans (PipelineWfiPermit.arbitration _ _ _ _ L E N T K) _).
   unfold PipelineWfiPermit.normal. fold old i. rewrite K,wfi. reflexivity.
 - refine (iff_trans (PipelineSfencePermit.arbitration _ _ _ _ L E N T K) _).
   unfold PipelineSfencePermit.normal. fold old i. rewrite (sf _ _ K). reflexivity.
Qed.
Lemma access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old) (K:control x):
 PipelineReturnGap.tail env s j <-> PipelineFetchReport.accepts old i=true /\ ~denied old x.
Proof.
 unfold PipelineReturnGap.tail. fold old i x.
 pose proof (separate _ K) as D.
 pose proof (iff_trans (iff_sym (PipelineAccess.exact _ _ _ _ L E N0 T M)) (arbitration T K)) as A.
 tauto.
Qed.
Lemma split_access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old):
 PipelineReturnGap.tail env s j <-> ~gap /\ tail.
Proof.
 unfold gap,tail. assert (D:control x \/ ~control x) by (unfold control;lia).
 destruct D as [K|K];[pose proof (access T M K)|];tauto.
Qed.
Lemma failure (M:~PipelineIrqAdmits.missed old) (G:gap):~PhysicalEvent.passes st 25.
Proof.
 intros P. destruct G as (T&K&D).
 exact (proj2 (proj2 (proj1 (arbitration T K) (proj2 (PipelineAccess.port _ _ _ _ L E M) P))) D).
Qed.
Lemma unchecked (G:gap):~PhysicalChecker.checked st.
Proof.
 intros C. destruct G as (T&K&D).
 exact (proj2 (proj2 (proj1 (arbitration T K)
   (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
    (conj (PipelineStable.checker_port st 25%nat C ltac:(lia))
          (PipelineStable.checker_port st 26%nat C ltac:(lia)))))) D).
Qed.
End Trace.
End PipelinePrivGap.
