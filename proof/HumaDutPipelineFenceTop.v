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
Module PipelineFenceTop.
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
Hypothesis Op:x mod 128=15.
Hypothesis W:PipelineWalk.fetch env s j i.
Lemma walk:WalkTrace.contract st i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 assert (D:PipelineWalk.request env s j i x).
 { split;[exact W|]. intros [A|A];lia. }
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) (PipelineWalk.memory _ _ _ _ L E N D))))) as Tr.
 assert (B:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
 pose proof (FetchValid.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as F.
 fold old st in F. unfold WalkTrace.contract. rewrite F,B.
 exact (WalkMode.refine _ _ _ _ L E Arb B (Refinement.translation_records _ _ _ _ L E Tr)).
Qed.
Let K:=proj2 (PipelineFenceDecode.selected _ _ _ _ L E T Op).
Lemma accepted:LoadDecode.accepted st=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Active.
 destruct (proj1 (orb_false_iff _ _) T) as [I S0].
 assert (U:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Active),<-(proj1 Arb). exact I. }
 assert (V:word st 99521=0).
 { apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 Arb I). exact S0. }
 unfold LoadDecode.accepted,flag. rewrite U,(NpcFetch.normal_fetch d st H Active U V). reflexivity.
Qed.
Let D:=proj1 (PipelineFenceDecode.selected _ _ _ _ L E T Op).
Theorem assemble:
 (forall n,(17<=n<=25 \/ 67<=n<=70)%nat -> PhysicalEvent.passes st n) ->
 (PhysicalChecker.checked st <-> Seip.stable (env j) old).
Proof.
 intro Z. pose proof (PipelineFenceBank.all _ _ _ _ L E K N T Arb accepted Op) as B.
 split.
 - intros H. apply B. intros n R. exact (PipelineStable.checker_port _ n H ltac:(lia)).
 - intros V. apply (PhysicalChecker.assemble _ _ _ _ L). intro U.
   destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M X].
   refine (conj M (conj walk (conj _ _))).
   + apply (FenceFetch.contract _ _ _ _ L E). intros _ _.
     change (FenceFetch.decoded (fst(s j)) i (FetchLine.instruction (fst(s j)) i)).
     rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
     fold i in X. rewrite <-X. exact D.
   + intros n R. destruct (le_dec 26 n),(le_dec n 61);[apply (proj2 B V)|apply Z|apply Z|apply Z];lia.
Qed.
End Step.
End PipelineFenceTop.
