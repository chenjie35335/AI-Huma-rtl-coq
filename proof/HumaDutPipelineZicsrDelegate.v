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

From Huma Require Import HumaDutPipelineZicsrModify HumaDutBankDut.

From Huma Require Import HumaDutPipelineZicsrBankValue HumaDutPipelineZicsrMiDeleg HumaDutPipelineZicsrMeDeleg HumaDutPipelineZicsrDelegRead
 HumaDutCsrPathReadValue HumaDutCsrPathHeld HumaDutTrapNextIrq HumaDutIrqDeleg HumaDutIrqCapture.
Module PipelineZicsrDelegate.
(* The reference preserves bits 31:16, 14 and 10 in MEDELEG. The DUT writes the entire word. *)
Definition warl old := Z.land (word old 323818) 0xffff4400 = Z.land (word old 235492) 0xffff4400.
Lemma merge x y : 0<=x<2^32 ->
 (x=Z.lor (Z.land y 0xffff4400) (Z.land x 0xbbff) <-> Z.land x 0xffff4400=Z.land y 0xffff4400).
Proof.
 intro B. split.
 - intro E. rewrite E at 1. rewrite Z.land_lor_distr_l,<- !Z.land_assoc. change (Z.lor (Z.land y 0xffff4400) (Z.land x 0)=Z.land y 0xffff4400). now rewrite Z.land_0_r,Z.lor_0_r.
 - intro E. rewrite <-E,<- Z.land_lor_distr_r. change (x=Z.land x (Z.ones 32)). now rewrite Z.land_ones,(Z.mod_small _ _ B) by lia.
Qed.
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



Lemma value : (bitSlice x 20 32=0x302 \/ bitSlice x 20 32=0x303) ->
 word old 323818=CsrNormalData.modify st.
Proof.
 intro D. refine (PipelineZicsrModify.equal _ _ _ _ L E N T Arb K A W Width _). intro V.
 destruct (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [Y Z].
 refine (PipelineZicsrDelegRead.reads _ _ _ _ L (CsrPathCommit.positive _ _ _ _ L E)
   (PipelineZicsrModify.width _ _ _ _ L E N T Arb K A W Width V) (eq_trans Y (eq_sym Z)) _).
 rewrite Z. exact D.
Qed.
Theorem medeleg : bitSlice x 20 32=0x302 -> (PhysicalEvent.passes st 42 <-> warl old).
Proof.
 intro X. pose proof (PipelineZicsrBankValue.actual _ _ _ _ L E N T Arb K A W Width 42%nat BankPins.csr42 ltac:(lia) eq_refl eq_refl X) as Y.
 fold old st in Y. rewrite Y.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&P&U).
 assert (S:word st 232769=word old 235492) by exact (CsrPathReadValue.captured _ _ _ CsrPathHeld.MEDeleg P U).
 rewrite (PipelineZicsrMeDeleg.value d st H),S,<- (value (or_introl X)).
 exact (merge _ _ (proj1 (PhysicalPc.get p old P 323818 32 198 9 ltac:(vm_compute;auto)))).
Qed.
Theorem mideleg : bitSlice x 20 32=0x303 -> PhysicalEvent.passes st 43.
Proof.
 intro X. apply (proj2 (PipelineZicsrBankValue.actual _ _ _ _ L E N T Arb K A W Width 43%nat BankPins.csr43 ltac:(lia) eq_refl eq_refl X)).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [b B]. fold old in B.
 assert (V:IrqDeleg.valid old).
 { unfold old. pose proof (CsrPathCommit.positive _ _ _ _ L E) as Nonzero.
   destruct j;[contradiction|exact (IrqDeleg.reachable _ _ _ _ P)]. }
 destruct (IrqSample.captured _ _ _ _ L) as (_&_&_&C). fold old st in C.
 change (word old 57389=BankRef.candidate st (BankPins.operands BankPins.csr43)).
 rewrite (PipelineZicsrMiDeleg.value d st H _ (eq_trans C (eq_sym V))),<- (value (or_intror X)).
 pose proof (TrapNextIrq.mid_drive b old B V) as Drive.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (proj2 (TrapNextIrq.gates b old B)))) as G.
 pose proof (proj2 (PipelineZicsrModify.both _ _ _ _ L E N T Arb K A W Width 0x303)) as W0.
 fold old i x in W0. unfold TrapNextIrq.delegates,TrapNextIrq.payload in Drive.
 rewrite (IrqDeleg.update b old B),G in Drive. unfold TrapNextIrq.dw in Drive.
 rewrite W0,X in Drive. exact Drive.
Qed.
End Trace.
End PipelineZicsrDelegate.
