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
Module PipelineAccess.
Import Bus.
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
Definition aligned:=
 let w:=PipelineWalkRequest.width (LoadHistory.key x) in
 let a:=PipelineDataEffective.address env s j in
 (w=32 -> a mod 4=0) /\ (w=16 -> a mod 2=0).
Definition allowed:=
 PipelineFetchReport.accepts old i=true /\
 (GprPositiveLookup.encoding x \/
 (PipelineBranch.supported x /\ PipelineBranchLow.aligned env s j) \/
 (StqProtocol.stores (LoadHistory.key x)=true /\ aligned /\ PipelineSv32Store.permit old i=true) \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ aligned /\ PipelineSv32Load.permit old i=true) \/
 (CsrPathRequest.candidate x=true /\ PipelineZicsrPermit.access old x) \/
 (x mod 128=15 /\ (LoadHistory.key x=15 \/ LoadHistory.key x=4111)) \/
 (FenceFetch.sf_key x=0x12000073 /\ PipelineSfencePermit.access old) \/
 ((x=0x30200073 \/ x=0x10200073) /\ PipelineReturnPermit.access old x) \/
 (x=0x10500073 /\ PipelineWfiPermit.access old)).
Hypothesis M:~PipelineIrqAdmits.missed old.
Let I:=proj2 (PipelineIrqAdmits.exact _) M.
Lemma alignment (Y:PipelineFetchReport.accepts old i=true)
 (K:StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true):
 FaultData.aligned st <-> aligned.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 assert (IRQ:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Act). unfold st. rewrite <-(proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I).
   exact (proj1 (proj1 (orb_false_iff _ _) T)). }
 unfold old,i in Y. rewrite <-(PipelineFetchReport.selected _ _ _ _ L) in Y.
 pose proof (proj1 (FaultFetch.clear d st H Act IRQ Y)) as Acc.
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N Acc) as X. fold st i x in X.
 assert (U: LoadDecode.store st=StqProtocol.stores (LoadHistory.key x) /\
   LoadDecode.load st=LoadHistory.loads (LoadHistory.key x) /\ LoadDecode.raw_size st=PipelineWalkRequest.width (LoadHistory.key x)).
 { unfold LoadDecode.raw_size,LoadDecode.size,LoadDecode.store,LoadDecode.load,hit,PipelineWalkRequest.width.
   rewrite LoadHistory.canonical,X. rewrite (Z.eqb_sym _ 8227),(Z.eqb_sym _ 4131),(Z.eqb_sym _ 35). repeat split. }
 destruct U as (S0&B&W).
 assert (Mem:flag st 209290=true).
 { rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_paths d st H Act))).
   unfold LoadDecode.memory. rewrite Acc,S0,B. exact (proj2 (orb_true_iff _ _) K). }
 unfold FaultData.aligned,aligned. rewrite W. unfold st. rewrite (PipelineDataEffective.memory _ _ _ _ L E N Mem). reflexivity.
Qed.
Lemma fields (K:StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true) (P:Prop):
 (PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\ P <->
 PipelineFetchReport.accepts old i=true /\ aligned /\ P).
Proof.
 split;intros (Y&R&U);split;[exact Y| |exact Y|].
 - exact (conj (proj1 (alignment Y K) R) U).
 - exact (conj (proj2 (alignment Y K) R) U).
Qed.
Lemma load (K:LoadHistory.loads (LoadHistory.key x)=true):CsrIrq.arbitration old st <->
 PipelineFetchReport.accepts old i=true /\ aligned /\ PipelineSv32Load.permit old i=true.
Proof.
 exact (iff_trans (PipelineLoadAccess.access _ _ _ _ L E N T I K) (fields (or_intror K) _)).
Qed.
Lemma port:CsrIrq.arbitration old st <-> PhysicalEvent.passes st 25.
Proof.
 unfold old,st. rewrite <-(PipelineTrapEvent.arbitration _ _ _ _ L E).
 split;[exact (@proj1 _ _)|]. intro P. split;[exact P|].
 exact (proj2 (proj2 (PipelineTrapEvent.pair _ _ _ _ L E))
    (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)).
Qed.
Lemma alu (K:GprPositiveLookup.encoding x):
 CsrIrq.arbitration old st <-> PipelineFetchReport.accepts old i=true.
Proof.
 rewrite port. exact (PipelineFetchReport.integer25 _ _ _ _ L E N
  (PipelineIntegerBundle.quiet _ _ _ _ L E N0 K T) I K).
Qed.
Lemma branch (B:PipelineBranch.supported x):CsrIrq.arbitration old st <->
 PipelineFetchReport.accepts old i=true /\ PipelineBranchLow.aligned env s j.
Proof.
 rewrite <-PipelineBranchLow.exact.
 assert (F:word old 89879=0).
 { destruct (Z.eq_dec (word old 89879) 0) as [Z|W];[exact Z|].
   pose proof (proj2 (PipelineRegular.classify _ _ _ _ L E N0 T (or_intror (or_introl B)) W)) as K.
   pose proof (StqFastTypeStore.load_opcode _ K) as O. fold i x in O.
   destruct (proj1 B) as [U|[U|U]];congruence. }
 rewrite port.
 pose proof (PipelineBruBusyFault.port _ _ _ _ L E N0 F I B) as R.
 rewrite (PipelineFetchReport.selected _ _ _ _ L) in R.
 split.
 - intro Y. destruct (proj1 R Y) as [V Z].
   exact (conj V (proj1 (PipelineBranchBefore.fault _ _ _ _ L E N T I B V) Z)).
 - intros [V Z]. exact (proj2 R (conj V (proj2 (PipelineBranchBefore.fault _ _ _ _ L E N T I B V) Z))).
Qed.
Lemma store (K:StqProtocol.stores (LoadHistory.key x)=true):CsrIrq.arbitration old st <->
 PipelineFetchReport.accepts old i=true /\ aligned /\ PipelineSv32Store.permit old i=true.
Proof.
 rewrite port. refine (iff_trans _ (fields (or_introl K) _)). exact (PipelineSv32Store.store25 _ _ _ _ L E N
  (PipelineRegular.store_quiet _ _ _ _ L E N0 T K) I K).
Qed.
Lemma forward:CsrIrq.arbitration old st -> allowed.
Proof.
 intro A. pose proof (PipelineDomain.decode _ _ _ _ L N E T A) as C.
 destruct (PipelineSystemExclude.excluded _ _ _ _ L E N T A) as (U&V&W).
 change (PipelineDomain.covered x) in C.
 destruct C as [G|[B|[S0|[D|[Z|[F|[Sf|[P|[Q|[Q|Q]]]]]]]]]].
 - exact (conj (proj1 (alu G) A) (or_introl G)).
 - destruct (proj1 (branch B) A) as [Y R]. split;[exact Y|]. right;left;exact (conj B R).
 - destruct (proj1 (store S0) A) as [Y R]. split;[exact Y|]. do 2 right;left;exact (conj S0 R).
 - destruct (proj1 (load D) A) as [Y R]. split;[exact Y|]. do 3 right;left;exact (conj D R).
 - destruct (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T Z) A) as (_&Y&R).
   split;[exact Y|]. do 4 right;left;exact (conj Z R).
 - split;[exact (proj2 (proj1 (PipelineFenceExact.arbitration _ _ _ _ L E N T (proj1 F) (proj2 F)) A))|].
   do 5 right;now left.
 - destruct (proj1 (PipelineSfencePermit.arbitration _ _ _ _ L E N T Sf) A) as (_&Y&R).
   split;[exact Y|]. do 6 right;left;exact (conj Sf R).
 - assert ((x=0x30200073 \/ x=0x10200073) \/ x=0x10500073) as [R|R] by (unfold PipelineSystemGates.special in P;tauto).
   + destruct (proj1 (PipelineReturnPermit.arbitration _ _ _ _ L E N T R) A) as (_&Y&H).
     split;[exact Y|]. do 7 right;left;exact (conj R H).
   + destruct (proj1 (PipelineWfiPermit.arbitration _ _ _ _ L E N T R) A) as (_&Y&H).
     split;[exact Y|]. do 8 right;exact (conj R H).
 - contradiction (U Q).
 - contradiction (V Q).
 - contradiction (W Q).
Qed.
Theorem exact:CsrIrq.arbitration old st <-> allowed.
Proof.
 split;[exact forward|].
 intros [Y [G|[[B R]|[[S0 R]|[[D R]|[[Z R]|[F|[[Sf R]|[[P R]|[Q R]]]]]]]]]].
 - exact (proj2 (alu G) Y).
 - exact (proj2 (branch B) (conj Y R)).
 - exact (proj2 (store S0) (conj Y R)).
 - exact (proj2 (load D) (conj Y R)).
 - exact (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T Z) (conj M (conj Y R))).
 - exact (proj2 (PipelineFenceExact.arbitration _ _ _ _ L E N T (proj1 F) (proj2 F)) (conj M Y)).
 - exact (proj2 (PipelineSfencePermit.arbitration _ _ _ _ L E N T Sf) (conj M (conj Y R))).
 - exact (proj2 (PipelineReturnPermit.arbitration _ _ _ _ L E N T P) (conj M (conj Y R))).
 - exact (proj2 (PipelineWfiPermit.arbitration _ _ _ _ L E N T Q) (conj M (conj Y R))).
Qed.
End Trace.
End PipelineAccess.
