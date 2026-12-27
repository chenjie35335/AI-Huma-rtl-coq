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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelinePassiveBank
 HumaDutFenceNextFetch HumaDutCsrPathDenied.
Module PipelineSfenceBank.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:FenceFetch.sf_key x=0x12000073.
Hypothesis R:RobFlags.kind old i=12.
Let B:FenceSlot.barrier (RobFlags.kind old i):=or_intror (or_intror R).
Lemma fetched:FenceFetch.sf_key (Sequential.fetch env s j i)=0x12000073.
Proof. unfold i. rewrite <-(proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact K. Qed.
Lemma quiet:PipelineSeipPassive.quiet env s j i.
Proof.
 split.
 - intros _. left. unfold Grant.access. pose proof (PipelineFenceBank.head _ _ _ _ L E B) as H.
   destruct H as [->|[->| ->]];reflexivity.
 - intro. unfold CsrRead.nonwrite. rewrite (FenceDenied.lower _ fetched).
   unfold CsrRead.modifies_only. cbn [In]. intuition discriminate.
Qed.
Lemma noreturn:Sequential.fetch env s j i<>0x30200073 /\ Sequential.fetch env s j i<>0x10200073.
Proof. pose proof fetched as F. split;intro U;rewrite U in F;discriminate F. Qed.
Theorem bank n:(26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> Seip.stable (env j) old)).
Proof.
 intro H. destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (proj1 (CsrPathDenied.normal _ _ D old (StoreRetirement.active _ _ _ _ L E) Arb T)) as Acc.
 unfold old at 1. rewrite <-(PipelineFenceBank.pin _ _ _ _ L E B).
 exact (PipelinePassiveBank.bank _ _ _ _ L E T Arb Acc
   (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) noreturn
   (or_intror (PipelineFenceBank.head _ _ _ _ L E B)) quiet n H).
Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> Seip.stable (env j) old).
Proof.
 split.
 - intro A. exact (proj1 (bank 37%nat ltac:(lia)) (A 37%nat ltac:(lia)) (or_introl eq_refl)).
 - intros P n J. exact (proj2 (bank n J) (fun _=>P)).
Qed.
End Trace.
End PipelineSfenceBank.
