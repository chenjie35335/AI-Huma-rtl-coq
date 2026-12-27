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
From Huma Require Import HumaDutPipelineZicsrReadTrap HumaDutCsrNormalTrim.
From Huma Require Import HumaDutPipelineZicsrRaw.
Module PipelineZicsrWideTrap.
Import CsrPathTrapHeld PipelineZicsrReadTrap.
Definition matches old a:= forall f, a=BankPins.addr (bank f) ->
 word old 323818=CsrNormalBitMatch.target a (word old (physical f)) (PipelineZicsrRaw.result old).
(* When MXL=2 the reference read operand is zero. Non-EPC writes
   must match every source bit observed by set/clear; MEPC and SEPC
   additionally impose their respective low-bit write policies. *)
Definition bits old a := forall f, a=BankPins.addr (bank f) ->
 let low:=CsrNormalBitMatch.low a in
 word old 323818 mod 2^low = CsrNormalBitMatch.preserved a (word old (physical f)) mod 2^low /\
 (forall b, low<=b<32 ->
   CsrNormalBitMatch.reads (CsrNormalPort.ctrl old) b (CsrNormalPort.operand old)=true ->
   Z.testbit (word old (physical f)) b=false).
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
Hypothesis Wide:bitSlice (word st 232775) 30 32=2.
Let Active:=StoreRetirement.active _ _ _ _ L E.
Let Both:=PipelineZicsrRaw.both _ _ _ _ L E N T Arb K A W.
Let Raw:CsrNormalData.modify st=PipelineZicsrRaw.result old:=PipelineZicsrRaw.modify _ _ _ _ L E N T Arb K A W Wide.
Lemma detail : matches old (bitSlice x 20 32) <-> bits old (bitSlice x 20 32).
Proof.
 set (a:=bitSlice x 20 32).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalTrim.bounded d st H) as Z. rewrite Raw in Z.
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [b B].
 pose proof (proj1 (PhysicalPc.get b old B 323818 32 198 9 ltac:(vm_compute;auto))) as Q.
 pose proof (CsrNormalPort.edge _ _ _ _ P) as D.
 change (word old 323818=CsrNormalBitMatch.drive (CsrNormalPort.ctrl old)
   (CsrNormalPort.operand old) (CsrNormalPort.read_csr old)) in D.
 rewrite D in Q. unfold matches,bits. cbv zeta.
 assert (U:forall f, word old 323818=CsrNormalBitMatch.target a (word old (physical f)) (PipelineZicsrRaw.result old) <->
   word old 323818 mod 2^CsrNormalBitMatch.low a =
      CsrNormalBitMatch.preserved a (word old (physical f)) mod 2^CsrNormalBitMatch.low a /\
   (forall b, CsrNormalBitMatch.low a<=b<32 ->
   CsrNormalBitMatch.reads (CsrNormalPort.ctrl old) b (CsrNormalPort.operand old)=true ->
   Z.testbit (CsrNormalPort.read_csr old) b=false)).
 { intro f. rewrite CsrNormalBitMatch.compare by exact Z.
   rewrite D. unfold PipelineZicsrRaw.result in *. rewrite (CsrNormalBitMatch.high _ _ _ _ _ Q Z).
   apply and_iff_compat_l. split;intros J h I0 R;specialize (J h I0 R);
     [rewrite Z.testbit_0_l in J;exact J|rewrite Z.testbit_0_l;exact J]. }
 assert (Read:forall f, a=BankPins.addr (bank f) -> word old (physical f)=CsrNormalPort.read_csr old).
 { intros f X. destruct (DutEdge.at_edge _ _ _ _ L) as (p&O&T0).
   assert (B0:CsrNormalPins.lookup (index f)=Some (bank f)) by (destruct f;reflexivity).
   pose proof (CsrPathReadValue.captured _ _ _ (CsrPathHeld.Trap f) O T0) as D0.
   change (word st (CsrRoute.pre (BankPins.cs (bank f)))=word old (physical f)) in D0.
   rewrite <-D0. apply (CsrNormalRead.dut p old st O T0 _ (CsrNormalRead.normal _ _ B0)).
   exact (eq_trans (proj2 (Both (BankPins.addr (bank f)))) (proj2 (Z.eqb_eq _ _) X)). }
 split;intros V f X;specialize (U f);specialize (V f X);rewrite <- (Read f X) in U;apply U;exact V.
Qed.
Lemma lane f : PhysicalEvent.passes st (index f) <->
 (bitSlice x 20 32=BankPins.addr (bank f) ->
 word old 323818=CsrNormalBitMatch.target (bitSlice x 20 32) (word old (physical f)) (PipelineZicsrRaw.result old)).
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

 destruct (Both (BankPins.addr (bank f))) as [Ref Dut]. fold old st i in Ref,Dut. fold x in Ref,Dut.
 fold old st i in Z. unfold CsrRoute.sampled,CsrNormalPins.value_of in *.
 rewrite Z,T0,G,Ref,Dut,D.
 destruct (Z.eqb_spec (bitSlice x 20 32) (BankPins.addr (bank f))) as [X|X].
 - rewrite (CsrNormalWrite.derive _ _ H _ _ B). unfold CsrNormalWrite.computed. rewrite D,Raw,X.
   split;[intros J _;destruct f;exact J|intros J;specialize (J eq_refl);destruct f;exact J].
 - split;[intros _ E0;contradiction|reflexivity].
Qed.
Theorem all :
 (forall n,In n [39;40;41;45;47;48]%nat -> PhysicalEvent.passes st n) <-> matches old (bitSlice x 20 32).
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
End PipelineZicsrWideTrap.
