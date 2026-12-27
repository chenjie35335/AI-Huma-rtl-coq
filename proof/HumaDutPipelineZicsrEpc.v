From Huma Require Import HumaDutCsrNormalStep.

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
From Huma Require Import HumaDutCsrNormalPins HumaDutCsrNormalDut HumaDutCsrNormalWrite
 HumaDutCsrNormalMasked HumaDutCsrNormalRead HumaDutCsrNormalReadBits HumaDutCsrNormalReadView
 HumaDutCsrNormalBitMatch HumaDutCsrNormalPort HumaDutCsrNormalRef.
From Huma Require Import HumaDutCsrNormalReadSelect.
Module PipelineZicsrEpc.
Definition matches old st a:=
 (a=0x341 -> CsrNormalPort.result old mod 4=CsrNormalPort.read_csr old mod 4) /\
 (a=0x141 -> CsrNormalPort.result old mod 2=0) /\
 (a=0x141 -> flag st 72518=true ->
   CsrNormalBitMatch.reads (CsrNormalPort.ctrl old) 1 (CsrNormalPort.operand old)=true ->
   Z.testbit (CsrNormalPort.read_csr old) 1=false).
Import CsrNormalReadSelect.
Import CsrNormalReadResult CsrNormalBitMatch CsrNormalReadBits.
Lemma visible_exact st a q :
 (forall h,low a<=h<32 -> observed_bit st h=true ->
  Z.testbit q h=Z.testbit (view st a q) h) <->
 (a=321 -> flag st 72518=true -> observed_bit st 1=true -> Z.testbit q 1=false).
Proof.
 unfold low,view,epc,bits. split.
 - intros R -> F O. specialize (R 1 ltac:(cbn;lia) O).
   rewrite F in R. change (Z.testbit q 1=Z.testbit (q/4*2^2) 1) in R.
   now rewrite <-(Z.shiftl_mul_pow2 (q/4) 2),Z.shiftl_spec_low in R by lia.
 - intros V i I O. symmetry.
   destruct (Z.eqb_spec a 833) as [->|M].
   + destruct (flag st 72518);[apply retain_high;lia|apply (high_mask _ _ _ 2);lia].
   + rewrite (proj2 (Z.eqb_neq 833 a) ltac:(lia)).
     destruct (Z.eqb_spec a 321) as [->|S].
     * destruct (flag st 72518) eqn:F;[|apply (high_mask _ _ _ 1);lia].
       destruct (Z.eq_dec i 1) as [->|D];[|apply retain_high;lia].
       rewrite (V eq_refl eq_refl O). change (Z.testbit (q/4*2^2) 1=false).
       now rewrite <-(Z.shiftl_mul_pow2 (q/4) 2),Z.shiftl_spec_low by lia.
     * rewrite (proj2 (Z.eqb_neq 321 a) ltac:(lia)). apply (high_mask _ _ _ 0);lia.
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


Lemma actual n c : (27<=n<=61)%nat ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 CsrNormalPins.lookup n=Some c -> bitSlice x 20 32=BankPins.addr c ->
 (PhysicalEvent.passes st n <-> matches old st (BankPins.addr c)).
Proof.
 intros R F B X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&P&U).
 destruct (Slots.on_trace _ _ _ _ L) as [Bound Sel].
 pose proof (PhysicalCsr.validated _ _ F) as Y.
 rewrite (CsrPrecise.exact_value _ _ H _ _ i Active R Y Bound (Sel _ (proj1 Y))).
 destruct (CsrNormal.selectors d st old H Active Arb T) as [S1 S2].
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalPins.references _ _ B d st H Active S1 S2)) as G.
 pose proof (CsrNormalDut.captured _ _ B p old st P U T) as T0.
 pose proof (PipelineZicsrModify.terminal _ _ _ _ L E N T K A) as Z.
 destruct (PipelineZicsrModify.both _ _ _ _ L E N T Arb K A W Width (BankPins.addr c)) as [E0 D0].
 fold old st i x in Z,E0,D0. rewrite X,Z.eqb_refl in E0,D0.
 unfold CsrRoute.sampled,CsrNormalPins.value_of in *.
 rewrite Z,T0,G,E0,D0,(CsrNormalWrite.derive d st H _ _ B).
 pose proof (CsrNormalPort.edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as Edge. fold old in Edge. rewrite Edge.
 pose proof (PipelineZicsrLink.linked _ _ _ _ L E N T K A W Width) as Link.
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ D0 E0 Link) as Q.
 refine (iff_trans (CsrNormalMasked.exact _ _ _ _ L Active Arb M c D0 E0 Q) _).
 destruct (CsrPathZicsr.operands _ _ _ _ L Active Arb M Q _ D0 E0) as [Y1 Y2].
 pose proof (CsrNormalRead.normal _ _ B) as S0.
 pose proof (CsrNormalRead.dut p old st P U c S0 D0) as Read.
 unfold consistent,low_bits,read_bits,matches. cbv zeta. fold old st in Y1,Y2 |- *.
 rewrite Read,Y1,Y2. unfold CsrNormalPort.result. rewrite Y1,Y2.
 unfold drive. rewrite <-and_assoc. apply and_iff_compat_l.
 destruct (Z.eq_dec (CsrNormalAligned.mode st) 1) as [V|V].
 - rewrite V. unfold reads. split;intros;discriminate.
 - pose proof (PipelineZicsrModify.width _ _ _ _ L E N T Arb K A W Width V) as RV.
   rewrite (CsrNormalReadView.actual _ _ H c S0 RV E0),Read.
   exact (visible_exact st _ _).
Qed.
End Trace.
End PipelineZicsrEpc.
