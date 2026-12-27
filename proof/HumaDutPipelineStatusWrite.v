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
From Huma Require Import HumaDutPipelineZicsrWrite HumaDutCsrWrite HumaDutCsrPathBank.
From Huma Require Import HumaDutPipelineZicsrSideIrq HumaDutPipelineZicsrGrant
 HumaDutCsrPathPacket HumaDutCsrNormalPort HumaDutCsrPathWrite.

From Huma Require Import HumaDutPipelineZicsrLink HumaDutPipelineZicsrPrior HumaDutCsrPathSource HumaDutCsrNormalData HumaDutCsrNormalAligned.
From Huma Require Import HumaDutPipelineZicsrModify HumaDutPipelineStatusDelta HumaDutPipelineStatusData HumaDutPipelineStatusPrior
 HumaDutStatusShadow HumaDutCsrNormalStatus HumaDutCsrNormalStep HumaDutLoadDecode.
Module PipelineStatusWrite.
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
Hypothesis Width:CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st.
Let Opr:=PipelineZicsrGrant.operands _ _ _ _ L E N T K A W Width.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.

Hypothesis D:bitSlice x 20 32=0x300 \/ bitSlice x 20 32=0x100.
Let m:=bitSlice x 20 32=?0x300.
Let both:=PipelineZicsrModify.both _ _ _ _ L E N T Arb K A W Width.
Lemma address : word st 216475=PipelineStatusPrior.addr m /\ word old 235494=PipelineStatusPrior.addr m.
Proof.
 destruct (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [B C].
 fold old st i x in B,C. rewrite B,C. unfold m. destruct D as [Y|Y];rewrite Y;split;reflexivity.
Qed.
Lemma masked : Z.land (word old 323818) (PipelineStatusPrior.mask m)=
 Z.land (CsrNormalData.modify st) (PipelineStatusPrior.mask m).
Proof.
 destruct (both (bitSlice x 20 32)) as [V U]. fold i x in V,U. rewrite Z.eqb_refl in V,U.
 pose proof (PipelineZicsrLink.linked _ _ _ _ L E N T K A W Width) as Link.
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ U V Link) as Q.
 destruct (CsrPathZicsr.operands _ _ _ _ L Active Arb M Q _ U V) as [Y Z].
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as R. fold old in R.
 rewrite R. apply (PipelineStatusPrior.modify_mask _ _ _ Y Z).
 intro J. exact (PipelineStatusPrior.reads _ _ _ _ m L
   (PipelineZicsrModify.width _ _ _ _ L E N T Arb K A W Width J) (proj1 address) (proj2 address)).
Qed.
Lemma post : word st 232791=PipelineStatusDelta.dut m (word old 235490) (word old 323818).
Proof.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 pose proof (proj2 (CsrNormalFinal.captured p old P st V T)) as R.
 pose proof (proj2 (both 0x300)) as U. pose proof (proj2 (both 0x100)) as Q. fold old i x in U,Q.
 assert (G:CsrNormalFinal.hit old=true).
 { unfold CsrNormalFinal.hit,CsrNormalInject.writes. rewrite U,Q.
   destruct D as [Y|Y];rewrite Y;reflexivity. }
 pose proof (gate_or p old P 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalInject.gate p old P 57281 239 57280 942 0x300 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalInject.gate p old P 57304 250 57303 953 0x100 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as B.
 rewrite R. unfold CsrNormalFinal.update. rewrite G,(StatusShadow.command p old P (eq_trans (ReadRoute.bit_value _ _ _ _ B) G)),U. reflexivity.
Qed.
Lemma reference : word st 100484=PipelineStatusDelta.reference m (word old 235490) (word old 323818).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 pose proof (proj1 (CsrNormalFinal.captured p old P st V T)) as Prev.
 destruct (CsrNormal.selectors d st old H Active Arb T) as [NoI NoT].
 destruct (CsrNormalStatus.reference d st H Active NoI NoT) as [_ R].
 assert (S:word st 100484=CsrNormalStatus.result st) by (unfold word at 1;rewrite R;reflexivity).
 pose proof (proj1 (both (bitSlice x 20 32))) as F. fold i x st in F. rewrite Z.eqb_refl in F.
 unfold BankRef.enabled,LoadDecode.accepted in F. rewrite !andb_true_iff in F.
 destruct F as [[[I B] Y] Z]. rewrite S. unfold CsrNormalStatus.result. rewrite B,
   (PipelineStatusData.value d st H m (proj1 address) Z),Prev.
 pose proof masked as Mask. unfold PipelineStatusDelta.reference,PipelineStatusData.put,PipelineStatusData.merge.
 destruct m;cbn [PipelineStatusPrior.mask] in Mask;rewrite Mask;reflexivity.
Qed.
Theorem exact : PhysicalEvent.passes st 33 <->
 PipelineStatusDelta.agrees m (word old 235490) (word old 323818).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [I R].
 pose proof (CsrPrecise.exact_value d st H 33 bank33 _ Active ltac:(lia) pin33 I (R _ (proj1 pin33))) as X.
 pose proof (PipelineZicsrModify.terminal _ _ _ _ L E N T K A) as Z.
 fold st i in X,Z. rewrite X. unfold CsrRoute.sampled. rewrite Z.
 change (word st 232791=word st 100484 <-> PipelineStatusDelta.agrees m (word old 235490) (word old 323818)).
 rewrite post,reference. apply PipelineStatusDelta.exact.
Qed.
End Trace.
End PipelineStatusWrite.
