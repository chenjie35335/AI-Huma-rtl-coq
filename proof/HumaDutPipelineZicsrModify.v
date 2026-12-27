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
Module PipelineZicsrModify.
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

Let Ready:=PipelineZicsrWrite.ready _ _ _ _ L E N T Arb K A W Opr.

Lemma terminal:CsrRoute.terminal st i=true.
Proof. exact (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E)
  (proj2 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A)))). Qed.
Lemma both a : BankRef.enabled st a=(bitSlice x 20 32=?a) /\ CsrReadonly.write old a=(bitSlice x 20 32=?a).
Proof.
 pose proof (PipelineZicsrWrite.grant _ _ _ _ L E N T K A W Opr) as G.
 destruct (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [Y Z].
 pose proof (CsrPathRoute.dut _ _ _ _ L E a) as J. fold old st i in J,G,Y,Z.
 rewrite terminal,G,Z,!andb_true_l in J.
 pose proof (proj1 Ready) as R. fold old st i in R. split;[rewrite CsrPathRoute.select,Y,R,G;reflexivity|exact J].
Qed.
Lemma equal : (CsrNormalAligned.mode st<>1 -> CsrNormalPort.read_csr old=CsrNormalData.prior st) ->
 word old 323818=CsrNormalData.modify st.
Proof.
 intro B. destruct (both (bitSlice x 20 32)) as [V U]. rewrite Z.eqb_refl in V,U.
 pose proof (PipelineZicsrLink.linked _ _ _ _ L E N T K A W Width) as Link.
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ U V Link) as Q.
 destruct (CsrPathZicsr.operands _ _ _ _ L Active Arb M Q _ U V) as [Y Z].
 exact (eq_trans (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L))
   (CsrNormalAligned.common _ _ (conj Y (conj Z B)))).
Qed.
Lemma width:CsrNormalAligned.mode st<>1 -> CsrNormalReadResult.rv32 st.
Proof.
 destruct (both (bitSlice x 20 32)) as [V U]. rewrite Z.eqb_refl in V,U.
 pose proof (PipelineZicsrValue.accepted _ _ _ _ L E T Arb) as Acc.
 pose proof (CsrPathRequest.retired _ _ _ _ L Active Arb M Acc) as F.
 pose proof (proj1 (CsrNormalImmediate.trace _ _ _ _ _ L Active V)) as Y.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as R. fold old st i in Y,F,R. rewrite Y,F. change (CsrNormalImmediate.command (CsrPathRequest.instruction s j old i)<>1 -> CsrNormalReadResult.rv32 st). rewrite R. exact Width.
Qed.
Lemma irq : (bitSlice x 20 32=0x304 \/ bitSlice x 20 32=0x104) ->
 word old 323818=CsrNormalData.modify st.
Proof.
 intro D. apply equal. intro B.
 destruct (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [Y Z].
 refine (PipelineZicsrPrior.reads _ _ _ _ L (CsrPathCommit.positive _ _ _ _ L E)
   (width B) (eq_trans Y (eq_sym Z)) _). rewrite Z. exact D.
Qed.
End Trace.
End PipelineZicsrModify.
