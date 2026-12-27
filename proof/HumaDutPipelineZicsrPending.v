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
Module PipelineZicsrPending.
Definition synchronized pins old x :=
 flag pins 6=true -> flag pins 5=Z.testbit
   (if bitSlice x 20 32=?0x344 then CsrNormalPort.result old else word old 235487) 9.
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
Lemma masks:
 (PhysicalEvent.passes st 37 <-> synchronized (env j) old x) /\
 (PhysicalEvent.passes st 51 <-> synchronized (env j) old x).
Proof.
 pose proof (CsrPathPacket.masks _ _ _ _ L E Arb M (CsrPathRoute.packet _ _ _ _ L E Arb M Ready)) as [V B].
 fold old st i in V,B. rewrite V,B.
 pose proof (CsrPathCommit.soft _ _ _ _ L E) as S0. fold old in S0.
 pose proof (PipelineZicsrWrite.grant _ _ _ _ L E N T K A W Opr) as G. fold old i in G.
 pose proof (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr) as [Y Z]. fold old st i x in Z.
 pose proof (CsrPathRoute.dut _ _ _ _ L E 0x344) as J. fold old st i in J.
 rewrite Z,G in J.
 pose proof (proj2 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A))) as C. fold old i in C.
 pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E) C) as T0. fold st i in T0.
 rewrite T0,!andb_true_l in J. unfold CsrPathWrite.machine in S0. rewrite J in S0.
 unfold CsrPathCommit.required,synchronized. fold old. rewrite S0. destruct (bitSlice x 20 32=?0x344);tauto.
Qed.
Hypothesis D:bitSlice x 20 32=0x344 \/ bitSlice x 20 32=0x144.
Lemma target : In (bitSlice x 20 32) PipelineZicsrSideIrq.targets.
Proof. cbn [In PipelineZicsrSideIrq.targets]. intuition congruence. Qed.
Lemma off a : a=0x304 \/ a=0x104 -> BankRef.enabled st a=false /\ CsrReadonly.write old a=false.
Proof.
 intro X. apply (PipelineZicsrWrite.off _ _ _ _ L E N T Arb K A W Opr).
 fold i x. lia.
Qed.
Lemma enable: PhysicalEvent.passes st 38 /\ PhysicalEvent.passes st 50.
Proof.
 destruct (off 0x304 (or_introl eq_refl)) as [V P].
 destruct (off 0x104 (or_intror eq_refl)) as [U Q].
 pose proof (proj2 (CsrNormalMasks.transitions _ _ _ _ L Active)) as Y. fold old st i in Y.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (PhysicalEvent.passes st 38 <-> PhysicalEvent.passes st 50) in Alias.
 enough (Z:PhysicalEvent.passes st 38) by exact (conj Z (proj1 Alias Z)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
 unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes.
 fold old st in P,Q,V,U. rewrite V,U,P,Q. destruct (CsrRoute.terminal st i);discriminate.
Qed.
Lemma extra n f c : PhysicalCsr.registered n=Some f -> CsrNormalPins.lookup n=Some c ->
 CsrRoute.wiring n f -> (17<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros R B Y Range.
 refine (CsrRoute.on_trace _ _ _ _ _ _ L Y Range (PhysicalCsr.transfer _ _ _
   (CsrNormalMisaLink.reduce _ _ _ _ L Active Arb M n f R _))).
 refine (CsrPathBank.remaining _ _ _ _ L E Arb M
   (PipelineZicsrWrite.ready _ _ _ _ L E N T Arb K A W Opr) n f c B T _).
 intro. rewrite (proj2 (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W Opr)).
 fold i x. unfold CsrPathBank.epc. repeat split;intros;lia.
Qed.
Theorem bank n : (26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> synchronized (env j) old x)).
Proof.
 intro R.
 destruct (Nat.eq_dec n 37) as [->|X];[rewrite (proj1 masks);tauto|].
 destruct (Nat.eq_dec n 51) as [->|Y];[rewrite (proj2 masks);tauto|].
 split;[intros _ Z;lia|intro].
 pose proof (PipelineZicsrSideIrq.status _ _ _ _ L E N T Arb K A W Opr target) as status.
 assert (G:n=26%nat \/ n=27%nat \/ PipelineSeipPassive.scope n \/ n=33%nat \/ n=49%nat \/ In n [39;40;41;45;47;48]%nat)
   by (unfold PipelineSeipPassive.scope,BankRead.checked;cbn;lia).
 destruct G as [->|[->|[B|[->|[->|J]]]]].
 - exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 26%nat ltac:(lia)).
 - exact (PipelinePassiveBank.privilege _ _ _ _ L E T Arb (PipelineZicsrRead.noreturn _ _ _ _ L E N K) (or_introl (proj1 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A))))).
 - destruct B as [BB|[BB|[BB|[->| ->]]]];try contradiction.
   + exact (PipelineZicsrSideIrq.checked _ _ _ _ L E N T Arb K A W Opr target n BB).
   + exact (proj1 enable).
   + exact (proj2 enable).
 - exact status.
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) status).
 - destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (extra 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
   + exact (extra 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
   + exact (extra 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
   + exact (extra 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
   + exact (extra 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
   + exact (extra 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> synchronized (env j) old x).
Proof.
 split.
 - intro X. exact (proj1 (proj1 masks) (X 37%nat ltac:(lia))).
 - intros P n B. exact (proj2 (bank n B) (fun _=>P)).
Qed.
End Trace.
End PipelineZicsrPending.
