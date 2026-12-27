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
From Huma Require Import HumaDutPipelineOperandDecode HumaDutRdDecode HumaDutPtwNextQuery
 HumaDutPipelineBranch HumaDutPipelineRegular HumaDutGprPositiveLookup HumaDutNpcDeepRaw
 HumaDutNpcDeepRob HumaDutNpcDeepVector HumaDutPipelineSystemGates HumaDutPipelineFenceDomain
 HumaDutCsrPathRequest HumaDutPipelineZicsrPermit HumaDutCsrPathDenied HumaDutFenceNextFetch.
From Huma Require Import HumaDutPipelineDomain HumaDutPipelineFetchReport HumaDutFaultFetch HumaDutModeNextRef.
Module PipelineTrapOrigin.
Import NoWrite PipelineOperandDecode.
Definition decoded x:=exists t, In t rows /\ In (pin t) FaultLegal.selectors /\ RdDecode.matches_word x t=true.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis A:PhysicalGuard.active st.
Hypothesis IRQ:word st 208728=0.
Lemma page:flag st 224154=negb (NpcFetch.fetched st).
Proof.
 pose proof (tap_bit _ _ H 208733 42 277 ltac:(vm_compute;auto)) as VM.
 pose proof (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)) as OK.
 pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as J.
 unfold flag in J. rewrite IRQ in J. change (PhysicalGuard.read d st 208728 false) in J.
 assert (V:PhysicalGuard.read d st 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
 pose proof (gate_neg _ _ H 224094 161 438 209065 _ ltac:(vm_compute;reflexivity) OK) as Bad.
 pose proof (gate_and _ _ H 224128 162 369 208733 224094 _ _ ltac:(vm_compute;reflexivity) VM Bad) as Err.
 pose proof (gate_and _ _ H 224140 167 92 104581 224128 _ _ ltac:(vm_compute;reflexivity) V Err) as Act.
 pose proof (gate_drop _ _ H 224154 190 106 208728 224140 _ _ ltac:(vm_compute;reflexivity) J Act) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ X). unfold NpcFetch.fetched,NpcFetch.vm,NpcFetch.valid_page.
 destruct (flag st 208733),(flag st 209065);reflexivity.
Qed.
Lemma accept:LoadDecode.accepted st=NpcFetch.fetched st.
Proof.
 destruct (NpcFetch.fetched st) eqn:V.
 - exact (proj1 (FaultFetch.clear d st H A IRQ V)).
 - destruct (LoadDecode.accepted st) eqn:W;[rewrite (PipelineTrapFence.fetch _ _ H W) in V;discriminate|reflexivity].
Qed.
Lemma brk:flag st 224209=LoadDecode.accepted st && (1048691=?word st 209152).
Proof.
 assert (K:flag st 209564=(1048691=?word st 209152)).
 { pose proof (PipelineOperandDecode.compare d st (Entry 209564 130 1048691 Full) H
    ltac:(split;[vm_compute;reflexivity|cbn [lit];lia])) as X.
   change (flag st 209564=(1048691=?word st 209152 mod 2^32)) in X.
   now rewrite (Z.mod_small _ _ (proj1 (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto)))) in X. }
 assert (Q:PhysicalGuard.read d st 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
 pose proof (gate_and _ _ H 224181 217 147 209125 209564 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) (tap_bit _ _ H 209564 198 130 ltac:(vm_compute;auto))) as X.
 pose proof (gate_and _ _ H 224197 221 667 104581 224181 _ _ ltac:(vm_compute;reflexivity) Q X) as Y.
 pose proof (gate_drop _ _ H 224209 246 101 208728 224197 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) Y) as Z.
 rewrite (ReadRoute.bit_value _ _ _ _ Z),K. unfold LoadDecode.accepted. now rewrite andb_true_l,andb_assoc.
Qed.
Lemma decode:existsb (flag st) FaultLegal.selectors=true <-> decoded (word st 209152).
Proof.
 rewrite existsb_exists. split.
 - intros (k&J&F). pose proof (PipelineDomain.subset _ J) as U.
   apply in_map_iff in U as (t&X&R). subst k. exists t. split;[exact R|].
   split;[exact J|]. now rewrite <-(PipelineOperandDecode.compare _ _ _ H (certified _ R)).
 - intros (t&R&J&F). exists (pin t). split;[exact J|]. now rewrite (PipelineOperandDecode.compare _ _ _ H (certified _ R)).
Qed.
Lemma illegal:LoadDecode.accepted st=true ->
 (flag st 224069=true <-> ~decoded (word st 209152) \/ flag st 224016=true).
Proof.
 intro Ac. unfold LoadDecode.accepted in Ac. rewrite andb_true_iff,negb_true_iff in Ac. destruct Ac as [I F].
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
 rewrite (ReadRoute.bit_value _ _ _ _ D4),<-decode.
 cbn [negb andb].
 rewrite orb_true_iff,negb_true_iff. destruct (existsb _ _);intuition discriminate.
Qed.
End Circuit.
End PipelineTrapOrigin.
