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
From Huma Require Import HumaDutPipelineFenceTop HumaDutPipelineFenceNext
 HumaDutPipelineFetchReport HumaDutFenceFaultArithmetic HumaDutIrqExact HumaDutIrqWinner
 HumaDutPipelineRetirement HumaDutPipelineDirect HumaDutPtwNextLineRecords.
From Huma Require Import HumaDutPipelineFencePorts.
Module PipelineFenceRetire.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition operation:=CsrIrq.synchronous old=false /\ x mod 128=15 /\
 (LoadHistory.key x=15 \/ LoadHistory.key x=4111) /\
 (PipelineDirect.direct old \/ (PipelineWalk.fetch env s j i /\ PipelineFetchReport.accepts old i=true)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:IrqWinner.admits old.
Hypothesis T:CsrIrq.taken old=false.
Hypothesis O:operation.
Lemma fetch:PipelineWalk.fetch env s j i /\ PipelineFetchReport.accepts old i=true.
Proof.
 destruct (proj2 (proj2 (proj2 O))) as [D|P];[|exact P].
 assert (U:PtwLineRecords.enabled old=false).
 { unfold PtwLineRecords.enabled. destruct D as [B|M].
   - unfold PipelineWalk.bare in B. now rewrite B.
   - now rewrite M,andb_false_r. }
 unfold PipelineWalk.fetch,PipelineFetchReport.accepts. fold old. rewrite U. split;[discriminate|reflexivity].
Qed.
Lemma arb:CsrIrq.arbitration old st.
Proof.
 pose proof (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I) as R. fold old st in R.
 split;[exact R|]. intros _. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (Z:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
   exact (eq_trans (eq_sym R) T). }
 destruct O as [U [Op [Key _]]].
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as Y. fold i x in Y.
 rewrite Y in Op,Key.
 pose proof (FenceFaultArithmetic.clear _ _ _ _ L E Z
  (eq_trans (PipelineFetchReport.selected _ _ _ _ L) (proj2 fetch)) Op Key) as B.
 unfold flag. fold st in B. rewrite B,U. reflexivity.
Qed.
Lemma normal:LdEnable.trap old=false.
Proof. unfold LdEnable.trap. now rewrite T,(proj1 O). Qed.
Let Op:=proj1 (proj2 O).
Let K:=proj2 (PipelineFenceDecode.selected _ _ _ _ L E normal Op).
Theorem checker:PhysicalChecker.checked st <-> Seip.stable (env j) old.
Proof.
 apply (PipelineFenceTop.assemble _ _ _ _ L E N normal arb Op (proj1 fetch)).
 intros n B. destruct (Nat.eq_dec n 24) as [->|U].
 - exact (PipelineFenceNext.next _ _ _ _ L E K N normal arb Op).
 - destruct (Nat.eq_dec n 25) as [->|V].
   + exact (PipelineFenceNext.event _ _ _ _ L arb).
   + exact (PipelineFencePorts.passes _ _ _ _ L E K N normal arb Op n ltac:(lia)).
Qed.
Theorem retire:~PipelineRetirement.mismatch env s j -> PhysicalChecker.checked st.
Proof.
 intro M. apply checker. intro B.
 destruct (Bool.bool_dec (flag (env j) 5) (Z.testbit (word old 235487) 9)) as [Y|Y];[exact Y|].
 exfalso. apply M. unfold PipelineRetirement.mismatch. fold old. rewrite T. left.
 exact (conj (PipelineFenceBank.single _ _ _ _ L E K) (conj B Y)).
Qed.
End Step.
End PipelineFenceRetire.
