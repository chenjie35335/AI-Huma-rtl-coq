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
Module PipelineZicsrValue.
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


Lemma accepted:LoadDecode.accepted st=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (proj1 (CsrPathDenied.normal _ _ H _ (StoreRetirement.active _ _ _ _ L E) Arb T)).
Qed.
Lemma related:CsrPathRequest.instruction s j old i=x.
Proof.
 unfold x,i. rewrite (PipelineZicsrRead.source _ _ _ _ L E N).
 exact (PipelineSeipProgress.source _ _ _ _ L E N).
Qed.
Variable f:CsrPathReadFamily.row.
Hypothesis Addr:bitSlice x 20 32=address f.
Hypothesis Width:CsrNormalReadResult.rv32 st.
Hypothesis Align:compatible s j f.
Hypothesis Protect:protected env s j (RobPhysical.index old i) f.
Lemma value:GprAddr.rd st x<>0 ->
 UValue.write st x (prior old i pc pc_in)=Some (value_at old f).
Proof.
 intro R. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (StoreRetirement.active _ _ _ _ L E) as Active.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as Fetch. fold st i in Fetch.
 pose proof (CsrPathRequest.retired _ _ _ _ L Active Arb
   (fun _=>proj1 (PipelineWidth.instruction _ _ _ _ L N E)) accepted) as Origin. fold old st i in Origin.
 rewrite accepted,Origin,related in Fetch.
 assert (B:word st 216475=address f).
 { pose proof (proj1 (CsrPathRequest.code x) K) as Y. rewrite <-Fetch in Y.
   rewrite (CsrPathField.address _ _ H Y Active accepted),Fetch. exact Addr. }
 apply CsrPathGpr.rd;[exact (proj1 (CsrNormalImmediate.instruction x (proj1 (CsrPathRequest.code x) K)))|exact R|].
 exact (sample _ _ _ _ f L (CsrPathCommit.positive _ _ _ _ L E) Width B Align).
Qed.
Lemma data : GprData.needs s j i.
Proof.
 unfold GprData.needs. fold st old. pose proof (PipelineZicsrAddress.instruction _ _ _ _ L E N) as Ins. fold old i in Ins. rewrite Ins.
 fold x. intros R y Y. rewrite (value R) in Y. injection Y as Z. rewrite <-Z.
 pose proof (PipelineZicsrRead.decoded _ _ _ _ L E N T K A) as Ty.
 pose proof (CsrPathMarkAddress.effect _ _ _ _ L E Arb
   (fun _=>proj1 (PipelineWidth.instruction _ _ _ _ L N E)) T Ty) as D.
 fold old st i in D. rewrite related in D.
 apply (proj2 (ArbReplay.exact_value _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L))).
 refine (PipelineZicsrProducer.path _ _ _ _ i f L E T _ _ _ N Ty Protect).
 - fold old. rewrite related. exact K.
 - fold old. rewrite related. exact Addr.
 - fold old. rewrite D. exact R.
Qed.
Theorem registers n:(67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. destruct (le_dec n 68).
 - exact (PipelineZicsrAddress.address _ _ _ _ L E N T Arb K A n ltac:(lia)).
 - exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>data)).
Qed.
End Trace.
End PipelineZicsrValue.
