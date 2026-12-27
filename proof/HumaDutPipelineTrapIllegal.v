From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathDenied
 HumaDutPipelineFetchReport HumaDutModeTrace HumaDutFaultFetch HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutPipelineZicsrTop.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineTrapFence HumaDutFenceNextFetch
 HumaDutFenceNextDenied HumaDutPipelineZicsrPermit HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineWfiGate HumaDutPipelineWfiEvent HumaDutFaultGate.

From Huma Require Import HumaDutPipelineSfencePermit HumaDutPipelineReturnPermit
 HumaDutPipelineWfiPermit HumaDutPipelineWfiSystem HumaDutPipelineSystemDebug
 HumaDutModeNextLegal HumaDutFenceNextDecode HumaDutReadRoute.
From Huma Require Import HumaDutPipelineTrapOrigin HumaDutPipelineTrapDecode HumaDutPipelineIllegalPermit
 HumaDutPipelineSystemPlain HumaDutPipelineDomain HumaDutPipelineSystemGates HumaDutPipelineFetchReport
 HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutGprPositiveLookup HumaDutStqFastTypeStore.
Module PipelineTrapIllegal.
Definition permitted old x:=
 (x mod 128<>115 \/ x=115 \/ x=1048691) \/
 (CsrPathRequest.candidate x=true /\ PipelineZicsrPermit.access old x) \/
 (FenceFetch.sf_key x=0x12000073 /\ PipelineSfencePermit.access old) \/
 ((x=0x30200073 \/ x=0x10200073) /\ PipelineReturnPermit.access old x) \/
 (x=0x10500073 /\ PipelineWfiPermit.access old).
Definition rejected old x:=~(PipelineTrapOrigin.decoded x /\ permitted old x).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Section Active.
Hypothesis V:LoadDecode.accepted st=true.
Let X:=PipelineZicsrPermit.instruction _ _ _ _ L E N V.
Lemma forward:PipelineTrapOrigin.decoded x -> flag st 224016=false -> permitted old x.
Proof.
 intros (t&R&_&U) F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof X as W. fold st i x in W. rewrite <-W in U.
 pose proof (PipelineDomain.classify st t R (proj1 (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto))) U) as C.
 rewrite W in C.
 destruct C as [A|[[B _]|[S0|[D|[Z|[[G _]|[Sf|[P|[Q|[Q|Q]]]]]]]]]].
 - left;left. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in A. lia.
 - left;left. unfold NpcDeepVector.legal in B. lia.
 - left;left. pose proof (StqFastTypeStore.store_opcode _ S0). lia.
 - left;left. pose proof (StqFastTypeStore.load_opcode _ D). lia.
 - right;left. exact (conj Z (proj1 (PipelineIllegalPermit.csr _ _ _ _ L E N V Z) F)).
 - left;left;lia.
 - do 2 right;left. exact (conj Sf (proj1 (PipelineIllegalPermit.sfence _ _ _ _ L E N V Sf) F)).
 - assert ((x=0x30200073 \/ x=0x10200073) \/ x=0x10500073) as [K|K] by (unfold PipelineSystemGates.special in P;tauto).
   + do 3 right;left. exact (conj K (proj1 (PipelineIllegalPermit.returns _ _ _ _ L E N V K) F)).
   + do 4 right. exact (conj K (proj1 (PipelineIllegalPermit.wfi _ _ _ _ L E N V K) F)).
 - left;right;now left.
 - left;right;now right.
 - contradiction (proj1 (PipelineIllegalPermit.dret _ _ _ _ L E N V Q) F).
Qed.
Lemma reverse:permitted old x -> flag st 224016=false.
Proof.
 intros [G|[[K P]|[[K P]|[[K P]|[K P]]]]].
 - destruct (Frame.at_edge _ _ _ _ L) as [d H]. apply (PipelineSystemPlain.clear d st H).
   pose proof X as W. fold st i x in W. rewrite <-W in G. exact G.
 - exact (proj2 (PipelineIllegalPermit.csr _ _ _ _ L E N V K) P).
 - exact (proj2 (PipelineIllegalPermit.sfence _ _ _ _ L E N V K) P).
 - exact (proj2 (PipelineIllegalPermit.returns _ _ _ _ L E N V K) P).
 - exact (proj2 (PipelineIllegalPermit.wfi _ _ _ _ L E N V K) P).
Qed.
End Active.
Theorem exact:word st 208728=0 -> (ModeNextCause.exception st=2 <->
 PipelineFetchReport.accepts old i=true /\ x<>1048691 /\ rejected old x).
Proof.
 intro IRQ. pose proof (PipelineTrapDecode.invalid _ _ _ _ L E N IRQ) as D. fold old st i x in D.
 rewrite D. pose proof (proj1 (proj2 (PipelineTrapDecode.pins _ _ _ _ L E N IRQ))) as A.
 split;intros (Y&B&R);split;[exact Y| |exact Y|];split;try exact B.
 - intros [H C]. destruct R as [R|R];[contradiction|].
   pose proof (reverse (eq_trans A Y) C). congruence.
 - destruct (flag st 224016) eqn:U;[now right|]. left. intro K.
   exact (R (conj K (forward (eq_trans A Y) K U))).
Qed.
End Step.
End PipelineTrapIllegal.
