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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutPipelineSeipBundle HumaDutCsrPathBundle
 HumaDutCsrPathRoute HumaDutCsrPathBank HumaDutBankStep HumaDutBankPins HumaDutCsrNormalBank
 HumaDutCsrPathZicsr HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrPins HumaDutStatusRoute
 HumaDutCsrPathTerminal HumaDutCsrNormalRead HumaEmbed.
From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory.
Module PipelineZicsrWrite.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.


Hypothesis W:CsrPathRequest.write x=true.
Hypothesis O:CsrPathBundle.operands env s j old x.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.

Lemma consistent:CsrPathBundle.consistent env s j old st i.
Proof.
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as Src. fold i x in Src.
 pose proof (PipelineSeipBundle.known _ _ _ _ L E N T
   (eq_trans (f_equal CsrPathRequest.candidate (eq_sym Src)) K)
   ltac:(fold i;rewrite <-Src;exact A)) as Z.
 apply (proj2 Z). fold i. rewrite <-Src,W. exact O.
Qed.
Lemma ready:CsrPathRoute.ready s j old st i.
Proof. exact (CsrPathBundle.ready _ _ _ _ L E Arb M consistent). Qed.
Lemma grant:CsrPathRoute.grant old i=true.
Proof.
 pose proof (proj1 (PipelineSeipBundle.exact_at _ _ _ _ L E N T) consistent) as [G _].
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as Src. fold i x in Src. fold i in G.
 rewrite <-Src,K,W in G. exact G.
Qed.
Lemma address : word st 216475 = bitSlice x 20 32 /\ word old 235494=bitSlice x 20 32.
Proof.
 destruct ready as [B R]. rewrite grant in B.
 pose proof (CsrPathRoute.reference _ _ _ _ L E Arb M B) as D.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Y.
 pose proof (CsrPathRoute.issued _ _ _ _ L E grant) as F.
 fold old i in Y,F. destruct (R grant) as [Z _].
 change (word st 216475=bitSlice (CsrPathRequest.instruction s j old i) 20 32) in D.
 change (CsrNormalIssue.address (CsrNormalSlotHistory.source s j)=bitSlice (CsrPathRequest.instruction s j old i) 20 32) in Z.
 rewrite Y in D,Z. split;[exact D|exact (eq_trans (eq_sym F) Z)].
Qed.
Lemma off a:bitSlice x 20 32<>a -> BankRef.enabled st a=false /\ CsrReadonly.write old a=false.
Proof.
 intro D. unfold BankRef.enabled,CsrReadonly.write.
 rewrite (proj1 address),(proj2 address),(proj2 (Z.eqb_neq _ _) D),!andb_false_r. auto.
Qed.
Lemma agree n c : BankPins.lookup n=Some c -> CsrNormalBank.shared n=true ->
 BankStep.agree old st i c.
Proof.
 intros B H. exact (CsrNormalMisaLink.bank_reduce _ _ _ _ L Active Arb M n c B
   (CsrPathBank.direct _ _ _ _ L E Arb M ready n c H B)).
Qed.
Lemma port n c: BankPins.lookup n=Some c -> PhysicalCsr.registered n=Some (BankPins.cs c) ->
 (17<=n<=70)%nat -> (CsrNormalBank.shared n=false -> bitSlice x 20 32<>BankPins.addr c) ->
 PhysicalEvent.passes st n.
Proof.
 intros B R Range D.
 apply (CsrRoute.on_trace _ _ _ _ _ _ L (PhysicalCsr.validated _ _ R) Range).
 apply PhysicalCsr.transfer. apply (BankStep.transition_at _ _ _ _ _ _ _ _ L Active R B).
 destruct (CsrNormalBank.shared n) eqn:Q;[exact (agree n c B Q)|].
 change (BankStep.agree old st i c). unfold BankStep.agree. cbv zeta.
 destruct (off _ (D eq_refl)) as [Y Z]. rewrite Y,Z,andb_false_r. exact I.
Qed.
End Trace.
End PipelineZicsrWrite.
