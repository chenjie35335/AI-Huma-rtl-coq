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
Module PipelineCsrPrivilege.
Import Bus.
Definition known x:=CsrPathRequest.candidate x=true /\ In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Definition denied old x:=
 let a:=bitSlice x 20 32 in let mode:=word old 235493 in
 mode<bitSlice a 8 10 \/
 (a=0x180 /\ mode=1 /\ Z.testbit (word old 235490) 20=true) \/
 (a=0xf14 /\ CsrPathRequest.write x=true).
Lemma table a:In a PipelineSeipKnownBus.addresses ->
 CsrPathLookup.supported a=true /\ CsrPathAccess.debug a=false /\ CsrPathAccess.ro a=(a=?0xf14).
Proof.
 assert (D:forallb (fun v=>CsrPathLookup.supported v && negb (CsrPathAccess.debug v)
   && Bool.eqb (CsrPathAccess.ro v) (v=?0xf14)) PipelineSeipKnownBus.addresses=true)
    by (vm_compute;reflexivity).
 intro H. pose proof (proj1 (forallb_forall _ _) D _ H) as R.
 rewrite !andb_true_iff,negb_true_iff,Bool.eqb_true_iff in R. tauto.
Qed.
Lemma permit old x:known x -> (PipelineZicsrPermit.access old x <-> ~denied old x).
Proof.
 intros [_ H]. destruct (table _ H) as (S0&D&R).
 unfold PipelineZicsrPermit.access,CsrPathPermit.deny,CsrPathAccess.virtual,CsrPathAccess.limit,
   TrapLogic.mode,denied. cbv zeta.
 rewrite S0,D,R. cbn [negb]. rewrite !orb_false_iff,Z.ltb_ge.
 rewrite <- !not_true_iff_false,!andb_true_iff,!Z.eqb_eq.
 change 384 with 0x180. intuition lia.
Qed.
Lemma separate x:known x -> ~PipelinePrivGap.control x /\ ~PipelineReturnGap.returns x.
Proof.
 intros [K _]. split.
 - intros [H|H];[rewrite H in K;discriminate|].
   apply CsrPathRequest.code in K. unfold CsrPathField.kind in K.
   rewrite (FenceDenied.lower _ H) in K. cbn [In] in K. lia.
 - intros [H|H];rewrite H in K;discriminate.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).

Definition gap:=LdEnable.trap old=false /\ known x /\ denied old x.
Definition tail:=(known x -> PipelineFetchReport.accepts old i=true) /\
 (~known x -> PipelinePrivGap.tail env s j).
Lemma outside:gap -> ~PipelineBranch.supported x.
Proof.
 intros (_&[K _]&_) [B _]. unfold NpcDeepVector.legal in B.
 rewrite (PipelineSeipRoute.opcode x ltac:(lia)) in K. discriminate.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).

Lemma arbitration (T:LdEnable.trap old=false) (K:known x):
 CsrIrq.arbitration old st <->
 ~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ ~denied old x.
Proof.
 refine (iff_trans (PipelineZicsrPermit.arbitration _ _ _ _ L E N T (proj1 K)) _).
 unfold PipelineZicsrPermit.normal. fold old i x. rewrite (permit _ _ K). reflexivity.
Qed.
Lemma access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old) (K:known x):
 PipelinePrivGap.tail env s j <-> PipelineFetchReport.accepts old i=true /\ ~denied old x.
Proof.
 unfold PipelinePrivGap.tail,PipelineReturnGap.tail. fold old i x.
 destruct (separate _ K) as [D R].
 pose proof (iff_trans (iff_sym (PipelineAccess.exact _ _ _ _ L E N0 T M)) (arbitration T K)) as A.
 tauto.
Qed.
Lemma split_access (T:LdEnable.trap old=false) (M:~PipelineIrqAdmits.missed old):
 PipelinePrivGap.tail env s j <-> ~gap /\ tail.
Proof.
 unfold gap,tail. assert (D:known x \/ ~known x).
 { unfold known. destruct (CsrPathRequest.candidate x), (in_dec Z.eq_dec (bitSlice x 20 32) PipelineSeipKnownBus.addresses);intuition discriminate. }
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

End PipelineCsrPrivilege.
