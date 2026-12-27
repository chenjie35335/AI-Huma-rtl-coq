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
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
Module PipelineZicsrTop.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Lemma codes: LoadHistory.key x<>115 /\ x mod 128=115.
Proof.
 rewrite <-PipelineFenceDecode.low. pose proof (proj1 (CsrPathRequest.code _) K) as C.
 unfold CsrPathField.kind in C. destruct C as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;try discriminate;reflexivity.
Qed.
Hypothesis W:PipelineWalk.fetch env s j i.
Lemma walk:WalkTrace.contract st i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 assert (D:PipelineWalk.request env s j i x).
 { split;[exact W|]. pose proof (proj2 codes);intros [B|B];lia. }
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) (PipelineWalk.memory _ _ _ _ L E N D))))) as Tr.
 assert (B:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
 pose proof (FetchValid.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as F.
 fold old st in F. unfold WalkTrace.contract. rewrite F,B.
 exact (WalkMode.refine _ _ _ _ L E Arb B (Refinement.translation_records _ _ _ _ L E Tr)).
Qed.
Lemma fence:FenceTrace.contract st i.
Proof.
 apply (FenceFetch.contract _ _ _ _ L E). intros _ _.
 change (FenceFetch.decoded (fst(s j)) i (FetchLine.instruction (fst(s j)) i)).
 rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as X. fold i x in X. rewrite <-X.
 destruct codes as [D O]. rewrite <-PipelineFenceDecode.low in O.
 split;[intros Y;rewrite Y in O;discriminate|].
 split;[intros Y;rewrite Y in O;discriminate|].
 intro B. contradiction (D (FenceDenied.lower _ B)).
Qed.
Hypothesis U:~PipelineSeipSurvivor.outstanding s j.
Hypothesis R:CsrPathRequest.write x=false.
Lemma bank:((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> Seip.stable (env j) old).
Proof.
 exact (PipelineZicsrRead.all _ _ _ _ L E N T Arb
   (PipelineFenceTop.accepted _ _ _ _ L E T Arb) K A R U).
Qed.
Lemma assemble:(forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n) ->
 Seip.stable (env j) old -> PhysicalChecker.checked st.
Proof.
 intros G V. apply (PhysicalChecker.assemble _ _ _ _ L). intros _.
 refine (conj (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) (conj walk (conj fence _))).
 intros n B. destruct (lt_dec n 24).
 - exact (PipelineZicsrPorts.passes _ _ _ _ L E N T Arb K n ltac:(lia)).
 - destruct (Nat.eq_dec n 24) as [->|F];[exact (PipelineZicsrNext.next _ _ _ _ L E N T Arb K A)|].
   destruct (Nat.eq_dec n 25) as [->|Hx];[exact (PipelineZicsrNext.event _ _ _ _ L Arb)|].
   destruct (le_dec n 61);[apply (proj2 bank V)|apply G];lia.
Qed.
Definition read:=
 Priority.event (env j) (env(S j)) old i /\ LdEnable.trap old=false /\
 CsrPathRequest.candidate x=true /\ In (bitSlice x 20 32) PipelineSeipKnownBus.addresses /\
 PipelineWalk.fetch env s j i /\ ~PipelineSeipSurvivor.outstanding s j /\
 CsrPathRequest.write x=false /\ PipelineZicsrRegisters.ready env s j i x.
Definition agrees:=~PipelineIrqAdmits.missed old /\ ModeNextCause.exception st=0 /\
 flag st 215646=false /\ Seip.stable (env j) old.
Lemma agreement:LdEnable.trap old=false ->
 ((CsrIrq.arbitration old st /\ Seip.stable (env j) old) <-> agrees).
Proof.
 intro B. destruct (proj1 (orb_false_iff _ _) B) as [I S0].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold CsrIrq.arbitration,agrees. unfold old,st.
 rewrite (IrqExact.presence_iff _ _ _ _ _ L E),PipelineIrqAdmits.exact.
 pose proof (PipelineTrapFault.exact _ _ H) as X.
 unfold old in I,S0. rewrite I,S0.
 destruct (flag (fst(s(S j))) 99521), (flag (fst(s(S j))) 215646),
   (Z.eq_dec (ModeNextCause.exception (fst(s(S j)))) 0);intuition congruence.
Qed.
End Step.
Theorem checker init env s j:DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 read env s j -> (PhysicalChecker.checked (fst(s(S j))) <-> agrees env s j).
Proof.
 intros L N (E&T&K&A&W&U&R&Z).
 rewrite <-(agreement _ _ _ _ L E T).
 split.
 - intro C. assert (B:CsrIrq.arbitration (fst(s j)) (fst(s(S j)))).
   { apply (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)).
     split;[exact (PipelineStable.checker_port _ 25%nat C ltac:(lia))|exact (PipelineStable.checker_port _ 26%nat C ltac:(lia))]. }
   split;[exact B|]. apply (proj1 (bank _ _ _ _ L E N T B K A U R)).
   intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
 - intros [B P]. exact (assemble _ _ _ _ L E N T B K A W U R
     (PipelineZicsrRegisters.registers _ _ _ _ L E N T B K A Z) P).
Qed.
End PipelineZicsrTop.
