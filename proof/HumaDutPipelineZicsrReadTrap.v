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

From Huma Require Import HumaDutCsrPathReadValue HumaDutCsrPathHeld HumaDutCsrPathTrapHeld.
Module PipelineZicsrReadTrap.
Import CsrPathTrapHeld.
Definition index f := match f with
 | MEPC=>39 | MCause=>40 | MTVal=>41 | SCause=>45 | SEPC=>47 | STVal=>48 end%nat.
Definition quiet old f :=
 CsrReadonly.write old (BankPins.addr (bank f))=true -> word old 323818=word old (physical f).
Definition unchanged old := forall f, quiet old f.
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



Hypothesis W:CsrPathRequest.write x=false.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Lemma off a : BankRef.enabled st a=false.
Proof.
 pose proof (CsrPathRequest.trace _ _ _ _ L Active Arb (fun _=>proj1 (PipelineWidth.instruction _ _ _ _ L N E))) as Q.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as F.
 cbv zeta in Q. fold old st i in Q,F. fold x in F. rewrite F,W,andb_false_r in Q. rewrite CsrPathRoute.select,Q. reflexivity.
Qed.
Lemma lane f : PhysicalEvent.passes st (index f) <-> quiet old f.
Proof.
 assert (R:(27<=index f<=61)%nat) by (destruct f;cbn;lia).
 assert (F:PhysicalCsr.registered (index f)=Some (BankPins.cs (bank f))) by (destruct f;reflexivity).
 assert (B:CsrNormalPins.lookup (index f)=Some (bank f)) by (destruct f;reflexivity).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as (p&P&U).
 destruct (Slots.on_trace _ _ _ _ L) as [Bound Sel].
 pose proof (PhysicalCsr.validated _ _ F) as Y.
 rewrite (CsrPrecise.exact_value _ _ H _ _ i Active R Y Bound (Sel _ (proj1 Y))).
 destruct (CsrNormal.selectors d st old H Active Arb T) as [S1 S2].
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalPins.references _ _ B d st H Active S1 S2)) as G.
 pose proof (CsrNormalDut.captured _ _ B p old st P U T) as T0.
 pose proof (PipelineZicsrModify.terminal _ _ _ _ L E N T K A) as Z.

 pose proof (CsrPathReadValue.captured _ _ _ (CsrPathHeld.Trap f) P U) as D.
 change (word st (CsrRoute.pre (BankPins.cs (bank f)))=word old (physical f)) in D.
 fold old st i in Z. unfold CsrRoute.sampled,CsrNormalPins.value_of,quiet in *.
 rewrite Z,T0,G,off,D.
 destruct (CsrReadonly.write old (BankPins.addr (bank f)));[tauto|split;[intros _ C;discriminate|reflexivity]].
Qed.
Theorem all :
 (forall n,In n [39;40;41;45;47;48]%nat -> PhysicalEvent.passes st n) <-> unchanged old.
Proof.
 split.
 - intros H f. apply (proj1 (lane f)). apply H. destruct f;cbn;tauto.
 - intros H n R. destruct R as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (proj2 (lane MEPC) (H MEPC)).
   + exact (proj2 (lane MCause) (H MCause)).
   + exact (proj2 (lane MTVal) (H MTVal)).
   + exact (proj2 (lane SCause) (H SCause)).
   + exact (proj2 (lane SEPC) (H SEPC)).
   + exact (proj2 (lane STVal) (H STVal)).
Qed.
End Trace.
End PipelineZicsrReadTrap.
