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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineFenceTop HumaDutPipelineFenceNext
 HumaDutPipelineFetchReport HumaDutFenceFaultArithmetic HumaDutIrqExact HumaDutIrqWinner
 HumaDutPipelineRetirement HumaDutPipelineDirect HumaDutPtwNextLineRecords.
From Huma Require Import HumaDutPipelineFencePorts.
From Huma Require Import HumaDutPipelineZicsrFetch HumaDutPipelineZicsrWalk
 HumaDutPipelineWalkReverse HumaDutPipelineFetchExact HumaDutWalkNextGate
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent.
Module PipelineFenceExact.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition operation:=Priority.event (env j) (env(S j)) old i /\
 LdEnable.trap old=false /\ x mod 128=15 /\
 (LoadHistory.key x=15 \/ LoadHistory.key x=4111).
Definition agreement:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\
 PipelineZicsrFetch.matches old i /\ Seip.stable (env j) old.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Op:x mod 128=15.
Hypothesis Key:LoadHistory.key x=15 \/ LoadHistory.key x=4111.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma arbitration:CsrIrq.arbitration old st <-> ~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (orb_false_iff _ _) T) as [I S0].
 assert (IRQ:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) <-> ~PipelineIrqAdmits.missed old)
  by exact (iff_trans (IrqExact.presence_iff _ _ _ _ _ L E) (PipelineIrqAdmits.exact _)).
 assert (Z:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) -> word st 208728=0).
 { intro B. apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A). exact (eq_trans (eq_sym B) I). }
 split.
 - intro B. split;[exact (proj1 IRQ (proj1 B))|].
   unfold old,i. rewrite <- (PipelineFetchReport.selected _ _ _ _ L).
   apply (NpcFetch.page_checked d st H A (Z (proj1 B))).
   apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 B I). exact S0.
 - intros [M V]. pose proof (proj2 IRQ M) as B. split;[exact B|]. intros _.
   pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as Y. fold i x in Y.
   pose proof Op as O. pose proof Key as K. rewrite Y in O,K.
   pose proof (FenceFaultArithmetic.clear _ _ _ _ L E (Z B)
    (eq_trans (PipelineFetchReport.selected _ _ _ _ L) V) O K) as G.
   unfold flag. fold st in G. rewrite G,S0. reflexivity.
Qed.
Section Normal.
Hypothesis Arb:CsrIrq.arbitration old st.
Let B:=proj1 (proj1 (orb_false_iff _ _) T).
Lemma absent:WalkGate.ask_d st=false /\ WalkGate.ask_d0 st=false.
Proof.
 destruct (WalkGate.ask_d st) eqn:Q.
 - destruct (proj1 (PipelineWalk.data_request _ _ _ _ L E N Q)) as [X|X];fold i x in X;lia.
 - unfold WalkGate.ask_d0,WalkGate.ask_d in *. rewrite andb_assoc,Q. auto.
Qed.
Lemma walk:WalkTrace.contract st i <-> PipelineZicsrFetch.matches old i.
Proof.
 unfold PipelineZicsrFetch.matches. destruct (PtwLineRecords.enabled old) eqn:V.
 - pose proof (proj2 (proj1 arbitration Arb)) as Ac.
   unfold st,i. rewrite (PipelineZicsrWalk.bridge _ _ _ _ L E Arb B).
   fold st old i. destruct absent as [D F]. unfold WalkMode.records. rewrite D,F.
   pose proof (PipelineFetchExact.exact _ _ _ _ L V Ac) as X. fold old st i in X.
   unfold PipelineFetchExact.records in X. tauto || intuition discriminate.
 - split;[intros _ Bad;discriminate|intros _].
   apply (PipelineFenceTop.walk _ _ _ _ L E N T Arb Op).
   unfold PipelineWalk.fetch. fold old. rewrite V. discriminate.
Qed.
Lemma necessary:PhysicalChecker.checked st -> PipelineZicsrFetch.matches old i.
Proof.
 intro Y. apply (proj1 walk).
 destruct (PipelineZicsrWalk.pins _ _ _ _ L E Arb B) as [(D&F&_) _].
 destruct absent as [P Q]. fold st in D,F.
 unfold WalkTrace.contract. rewrite D,F,P,Q. split;[discriminate|]. split;[discriminate|].
 apply (PipelineWalkReverse.fetch _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)).
 intros n H. exact (PipelineStable.checker_port _ n Y ltac:(lia)).
Qed.
Let K:=proj2 (PipelineFenceDecode.selected _ _ _ _ L E T Op).
Let D:=proj1 (PipelineFenceDecode.selected _ _ _ _ L E T Op).
Lemma stable:PipelineZicsrFetch.matches old i ->
 (PhysicalChecker.checked st <-> Seip.stable (env j) old).
Proof.
 intro W. assert (Z:forall n,(17<=n<=25 \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n).
 {  intros n Range. destruct (Nat.eq_dec n 24) as [->|U].
 - exact (PipelineFenceNext.next _ _ _ _ L E K N T Arb Op).
 - destruct (Nat.eq_dec n 25) as [->|V].
   + exact (PipelineFenceNext.event _ _ _ _ L Arb).
   + exact (PipelineFencePorts.passes _ _ _ _ L E K N T Arb Op n ltac:(lia)).
 }
 pose proof (PipelineFenceTop.accepted _ _ _ _ L E T Arb) as accepted.
 pose proof (PipelineFenceBank.all _ _ _ _ L E K N T Arb accepted Op) as Bank.
 split.
 - intros H. apply Bank. intros n R. exact (PipelineStable.checker_port _ n H ltac:(lia)).
 - intros V. apply (PhysicalChecker.assemble _ _ _ _ L). intro U.
   destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M X].
   refine (conj M (conj (proj2 walk W) (conj _ _))).
   + apply (FenceFetch.contract _ _ _ _ L E). intros _ _.
     change (FenceFetch.decoded (fst(s j)) i (FetchLine.instruction (fst(s j)) i)).
     rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
     fold i in X. rewrite <-X. exact D.
   + intros n R. destruct (le_dec 26 n),(le_dec n 61);[apply (proj2 Bank V)|apply Z|apply Z|apply Z];lia.
Qed.
End Normal.
Theorem checker:PhysicalChecker.checked st <-> agreement.
Proof.
 unfold agreement. split.
 - intro Y. assert (R:CsrIrq.arbitration old st).
   { apply (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)).
     split;[exact (PipelineStable.checker_port _ 25%nat Y ltac:(lia))|exact (PipelineStable.checker_port _ 26%nat Y ltac:(lia))]. }
   pose proof (necessary R Y) as W. destruct (proj1 arbitration R) as [M V].
   exact (conj M (conj V (conj W (proj1 (stable R W) Y)))).
 - intros (M&V&W&G). exact (proj2 (stable (proj2 arbitration (conj M V)) W) G).
Qed.
End Step.
End PipelineFenceExact.
