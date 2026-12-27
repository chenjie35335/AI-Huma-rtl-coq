From Huma Require Import HumaDutArbHistory.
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
From Huma Require Import HumaDutPipelineZicsrPermit HumaDutPipelineZicsrValue HumaDutCsrPathMarkLookup.
From Huma Require Import HumaDutPipelineZicsrResult HumaDutPipelineZicsrView HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample HumaDutPipelineGprReverse HumaDutCsrPathAliasRead.
Module PipelineZicsrReturn.
Import CsrPathReadFamily.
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


Let f:=PipelineZicsrRegisters.field (bitSlice x 20 32).
Definition returned:=bitSlice x 7 12<>0 ->
 if PipelineZicsrBypass.pending f then PipelineZicsrSample.sample s j i f=value_at old f
 else PipelineZicsrView.visible old st f.
Lemma same (g:row) : PipelineZicsrBypass.pending g=false ->
 PipelineZicsrSample.sample s j i g=value_at old g.
Proof. destruct g as [c|[]| | ];intros;try reflexivity;discriminate. Qed.
Lemma needed: GprData.needs s j i <-> returned.
Proof.
 unfold returned. destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|NZ].
 { split;[tauto|]. intros _. exact (PipelineGprReverse.needs _ _ _ _ L E
    (PipelineZicsrAddress.zero _ _ _ _ L E N T Arb K A Z 69%nat ltac:(lia))). }
 pose proof (PipelineZicsrResult.result _ _ _ _ L E N T Arb K NZ) as R. fold old st i x in R.
 rewrite R. assert (Addr:bitSlice x 20 32=address f) by exact (PipelineZicsrRegisters.lookup _ A).
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Rel. fold old i x in Rel.
 assert (Y:ArbReplay.read s j i=PipelineZicsrSample.sample s j i f).
 { refine (PipelineZicsrSample.path _ _ _ _ i f L E T _ _
     (PipelineZicsrResult.request _ _ _ _ L E N T Arb K A NZ) N
     (PipelineZicsrRead.decoded _ _ _ _ L E N T K A)).
   - fold old. rewrite Rel. exact K.
   - fold old. rewrite Rel. exact Addr. }
 assert (B:word st 216475=address f).
 { rewrite <-Addr. exact (proj2 (PipelineZicsrResult.decoded _ _ _ _ L E N T Arb K)). }
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as Pos.
 rewrite Y. destruct (PipelineZicsrBypass.pending f) eqn:P.
 - pose proof (PipelineZicsrBypass.bypass _ _ _ _ f L Pos P B) as G. fold st old in G. rewrite G. tauto.
 - rewrite (same f P). pose proof (PipelineZicsrView.sample _ _ _ _ f L Pos B) as V.
   fold st old in V. split;[intros H _;apply (proj1 V);exact (eq_sym H)|intro H;exact (eq_sym (proj2 V (H NZ)))].
Qed.
Theorem registers: (forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n) <-> returned.
Proof.
 rewrite <-needed. split.
 - intro P. exact (PipelineGprReverse.needs _ _ _ _ L E (P 69%nat ltac:(lia))).
 - intros D n R. destruct (le_dec n 68).
   + exact (PipelineZicsrAddress.address _ _ _ _ L E N T Arb K A n ltac:(lia)).
   + exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>D)).
Qed.
End Trace.
End PipelineZicsrReturn.
