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
Module PipelineZicsrSideIrq.
Definition targets := [0x344;0x144;0x304;0x104].
Lemma missing n a : Unimplemented.address n=Some a -> ~ In a targets.
Proof.
 assert (F:forallb (fun k=>match Unimplemented.address k with
  | Some x => negb (existsb (Z.eqb x) targets) | None=>true end) (seq 0 62)=true)
   by (vm_compute;reflexivity).
 intros E I. assert (B:(n<62)%nat).
 { destruct (le_dec 62 n);[|lia]. replace n with (62+(n-62))%nat in E by lia. discriminate. }
 pose proof (proj1 (forallb_forall _ _) F n (proj2 (in_seq 62 0 n) ltac:(lia))) as P. cbn beta in P.
 rewrite E in P. apply negb_true_iff in P. assert (Z:existsb (Z.eqb a) targets=true)
 by (apply existsb_exists;exists a;split;[exact I|apply Z.eqb_refl]). congruence.
Qed.
Lemma unshared n c : BankPins.lookup n=Some c -> CsrNormalBank.shared n=false ->
 ~ In (BankPins.addr c) targets.
Proof.
 assert (F:forallb (fun k=>match BankPins.lookup k with
  | Some d => CsrNormalBank.shared k || negb (existsb (Z.eqb (BankPins.addr d)) targets)
  | None=>true end) (seq 0 54)=true) by (vm_compute;reflexivity).
 intros E Y I. assert (B:(n<54)%nat).
 { destruct (le_dec 54 n);[|lia]. replace n with (54+(n-54))%nat in E by lia. discriminate. }
 pose proof (proj1 (forallb_forall _ _) F n (proj2 (in_seq 54 0 n) ltac:(lia))) as P. cbn beta in P.
 rewrite E,Y,orb_false_l in P. apply negb_true_iff in P.
 assert (Z:existsb (Z.eqb (BankPins.addr c)) targets=true)
 by (apply existsb_exists;exists (BankPins.addr c);split;[exact I|apply Z.eqb_refl]). congruence.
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
Hypothesis O:CsrPathBundle.operands env s j old x.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.

Hypothesis D: In (bitSlice x 20 32) targets.
Lemma address:word st 216475=bitSlice x 20 32 /\ word old 235494=bitSlice x 20 32.
Proof. exact (PipelineZicsrWrite.address _ _ _ _ L E N T Arb K A W O). Qed.
Lemma off a:~In a targets -> BankRef.enabled st a=false /\ CsrReadonly.write old a=false.
Proof. intro H. apply (PipelineZicsrWrite.off _ _ _ _ L E N T Arb K A W O). intro B. apply H. rewrite <-B. exact D. Qed.
Lemma pair:PhysicalEvent.passes st 28 /\ PhysicalEvent.passes st 32.
Proof.
 apply (proj2 (CsrPrecise.readonly _ _ _ _ L Active)). intro.
 destruct (off 0x301 ltac:(cbn;intuition discriminate)) as [_ Y].
 destruct (off 0xf14 ltac:(cbn;intuition discriminate)) as [_ Z].
 change (CsrWrite.hold old). unfold CsrWrite.hold. rewrite Y,Z. split;discriminate.
Qed.
Lemma checked n: BankRead.checked n -> PhysicalEvent.passes st n.
Proof.
 intro B. destruct (BankRead.classify n B) as [Y|[->|[->|[[a U]|[c [F R]]]]]].
 - exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
 - exact (proj1 pair).
 - exact (proj2 pair).
 - refine (proj2 (CsrExact.exact_bank _ _ _ _ L Active) _ n a U).
   intros m b G S0. exfalso. apply (missing _ _ G).
   assert (V:word st 216475=b) by (unfold st,word;rewrite (proj2 S0);reflexivity).
   rewrite <-V,(proj1 address). exact D.
 - apply (PipelineZicsrWrite.port _ _ _ _ L E N T Arb K A W O n c F R ltac:(unfold BankRead.checked in B;lia)).
   intros S0 X. apply (unshared n c F S0). now rewrite <-X.
Qed.
Lemma status:PhysicalEvent.passes st 33.
Proof.
 apply (StatusRoute.on_trace _ _ _ _ L E Arb M).
 change (StatusRoute.unrelated s j old i). unfold StatusRoute.unrelated. cbv zeta.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Y. fold old i x in Y.
 rewrite Y. split;[exact T|]. split;[exact (PipelineZicsrRead.decoded _ _ _ _ L E N T K A)|].
 assert (X:bitSlice x 20 32<>0x300 /\ bitSlice x 20 32<>0x100) by (cbn [targets In] in D;intuition congruence).
 split;[tauto|]. split;[tauto|]. unfold StatusRoute.retained_status. cbv zeta. intros _ q _ _ _. rewrite (proj2 address). split;intuition.
Qed.
End Trace.
End PipelineZicsrSideIrq.
