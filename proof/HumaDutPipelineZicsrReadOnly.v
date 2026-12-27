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
From Huma Require Import HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutCsrNormalRead.
From Huma Require Import HumaDutIrqCapture HumaDutIrqBits HumaDutCsrNormalAlias HumaDutCsrPathWrite HumaDutPipelineZicsrModify.
From Huma Require Import HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrBankRead HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutPipelineZicsrStale HumaDutPipelineZicsrTop.
Module PipelineZicsrReadOnly.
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
Definition retained pins prev now :=
 PipelineZicsrBankRead.unchanged prev now /\ PipelineZicsrReadTrap.unchanged prev /\
 PipelineStaleMasks.ok33 prev /\ PipelineStaleMasks.ok38 prev /\
 PipelineZicsrReadPending.same_bits pins prev.
Definition agrees:=if flag old 57254 then retained (env j) old st else Seip.stable (env j) old.
Lemma groups (main trap status enable pending:Prop)
 (Main:(forall n,BankRead.checked n -> PhysicalEvent.passes st n) <-> main)
 (Trap:(forall n,In n [39;40;41;45;47;48]%nat -> PhysicalEvent.passes st n) <-> trap)
 (S:(PhysicalEvent.passes st 33 <-> status) /\ (PhysicalEvent.passes st 49 <-> status))
 (I:(PhysicalEvent.passes st 38 <-> enable) /\ (PhysicalEvent.passes st 50 <-> enable))
 (P0:(PhysicalEvent.passes st 37 <-> pending) /\ (PhysicalEvent.passes st 51 <-> pending)):
 (forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> main /\ trap /\ status /\ enable /\ pending.
Proof.
 destruct S as [Status Alias]. destruct I as [Enable AliasE]. destruct P0 as [Pending AliasP].
 split.
 - intro Y. refine (conj (proj1 Main _) (conj (proj1 Trap _)
     (conj (proj1 Status (Y 33%nat ltac:(lia))) (conj (proj1 Enable (Y 38%nat ltac:(lia)))
        (proj1 Pending (Y 37%nat ltac:(lia))))))).
   + intros n R. apply Y. unfold BankRead.checked in R. lia.
   + intros n R. apply Y. cbn in R. lia.
 - intros (B&D&U&V&P) n R.
   assert (Cases:n=26%nat \/ n=27%nat \/ BankRead.checked n \/ In n [39;40;41;45;47;48]%nat \/
    n=33%nat \/ n=49%nat \/ n=38%nat \/ n=50%nat \/ n=37%nat \/ n=51%nat) by (unfold BankRead.checked;cbn;lia).
   destruct Cases as [->|[->|[H|[H|[->|[->|[->|[->|[->| ->]]]]]]]]].
   + exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 26%nat ltac:(lia)).
   + exact (PipelinePassiveBank.privilege _ _ _ _ L E T Arb
      (PipelineZicsrRead.noreturn _ _ _ _ L E N K)
      (or_introl (proj1 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A))))).
   + exact (proj2 Main B n H).
   + exact (proj2 Trap D n H).
   + exact (proj2 Status U).
   + exact (proj2 Alias U).
   + exact (proj2 Enable V).
   + exact (proj2 AliasE V).
   + exact (proj2 Pending P).
   + exact (proj2 AliasP P).
Qed.
Lemma whole : (forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> retained (env j) old st.
Proof.
 exact (groups _ _ _ _ _
   (PipelineZicsrBankRead.all _ _ _ _ L E N T Arb K A W)
   (PipelineZicsrReadTrap.all _ _ _ _ L E N T Arb K A W)
   (PipelineStaleMasks.status _ _ _ _ L E N T Arb K A W)
   (PipelineStaleMasks.enable _ _ _ _ L E N T Arb K A W)
   (PipelineZicsrReadPending.aliases _ _ _ _ L E N T Arb K A W)).
Qed.
Theorem all : (forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> agrees.
Proof.
 unfold agrees. destruct (flag old 57254) eqn:F;[exact whole|].
 refine (PipelineZicsrTop.bank _ _ _ _ L E N T Arb K A _ W).
 intro O. pose proof (proj1 (PipelineZicsrStale.fire _ _ _ _ L E N T K A) O) as H.
 fold old in H. congruence.
Qed.
End Trace.
End PipelineZicsrReadOnly.
