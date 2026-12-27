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
From Huma Require Import HumaDutCsrNormalStep HumaDutModeNextFault HumaDutFaultLegal.
Module PipelineFenceDomain.
Lemma decode d st old : observed d st -> PhysicalGuard.active st -> CsrIrq.arbitration old st ->
 LdEnable.trap old=false -> exists k, In k FaultLegal.selectors /\ flag st k=true.
Proof.
 intros H A C T. destruct (CsrNormal.selectors _ _ _ H A C T) as [I W].
 pose proof (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) W) as S.
 pose proof (NpcFetch.normal_fetch d st H A (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) I) S) as U.
 assert (F:flag st 209125=true) by (unfold flag;rewrite U;reflexivity).
 pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as P. rewrite F in P.
 pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as V. rewrite I in V.
 pose proof (tap_bit _ _ H 224016 824 15 ltac:(vm_compute;auto)) as Y.
 assert (Q : PhysicalGuard.read d st 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
 pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) P Y) as D1.
 pose proof (FaultLegal.chain d st H FaultLegal.route FaultLegal.wired) as R.
 change (PhysicalGuard.read d st 216342 (negb (existsb (flag st) FaultLegal.selectors))) in R.
 pose proof (gate_and d st H 216352 431 490 209125 216342 _ _ ltac:(vm_compute;reflexivity) P R) as R1.
 pose proof (gate_and d st H 216363 433 654 104581 216352 _ _ ltac:(vm_compute;reflexivity) Q R1) as R2.
 pose proof (gate_drop d st H 216371 436 942 208728 216363 _ _ ltac:(vm_compute;reflexivity) V R2) as D.
 pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) D D1) as D2.
 pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) Q D2) as D3.
 pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) V D3) as D4.
 pose proof (ReadRoute.bit_value _ _ _ _ D4) as L. unfold flag at 1 in L.
 rewrite (ModeNextFault.no_illegal d st H S) in L.
 destruct (existsb (flag st) FaultLegal.selectors) eqn:D0;[exact (proj1 (existsb_exists _ _) D0)|discriminate L].
Qed.
Theorem asserted init env s j :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) old i ->
 LdEnable.trap old=false -> CsrIrq.arbitration old st ->
 exists k, In k FaultLegal.selectors /\ flag st k=true.
Proof.
 intros L old st i E T Arb. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (decode d st old H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) Arb T).
Qed.
End PipelineFenceDomain.
