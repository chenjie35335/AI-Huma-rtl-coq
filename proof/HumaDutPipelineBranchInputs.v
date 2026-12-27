From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutBus HumaDutLoadCore HumaDutSlots
 HumaDutPriority HumaDutEdge HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrPathExact
 HumaDutStqFastTypeQNoA HumaDutPipelineBranch HumaDutMatchReplay HumaDutNpcDeepRecord
 HumaDutNpcDeepRelay HumaDutSeqCompare HumaDutChecker HumaDutCsrEvent.
From coqutil.Z Require Import BitOps.
Import Frame Bus LoadLogic.
Local Open Scope Z_scope.
From HumaDut Require Import HumaCircuit HumaRTLIL.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaDutOrdinaryEntry.

From Huma Require Import HumaDutAddMove HumaDutPipelineFlow HumaDutPipelineWidth
 HumaDutPipelineBranchOwner HumaDutPipelineBranchSample HumaDutPipelineBranchPorts
 HumaDutPipelineSourceValue HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutStqDataVersion HumaDutLoadDecode HumaDutNpcFetch
 HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineWakeSource HumaDutWbRobNonzero HumaDutRobDonePhysical HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepDecision HumaDutPipelineSymmetry.
From Huma Require Import HumaDutPipelineFetchReport HumaDutIrqExact HumaDutIrqWinner HumaDutCsrIrq
 HumaDutLdStep HumaDutLdEnable HumaDutNpcNextImm HumaDutNpcDeepRob HumaDutNpcDeepRaw
 HumaDutNpcDeepVector HumaDutPipelineZicsrPermit HumaDutFaultFetch HumaDutGprOrigin HumaDutGprOriginMatch.
Module PipelineBranchInputs.
Section Retire.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis I:IrqWinner.admits old.
Hypothesis B:PipelineBranch.supported x.
Hypothesis F:PipelineFetchReport.accepts old i=true.
Lemma active:LoadDecode.accepted st=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (proj2 (IrqExact.presence_iff _ _ _ _ i L E) I) as R.
 assert (Z:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A). exact (eq_trans (eq_sym R) (proj1 (proj1 (orb_false_iff _ _) T))). }
 exact (proj1 (FaultFetch.clear d st H A Z (eq_trans (PipelineFetchReport.selected _ _ _ _ L) F))).
Qed.
Lemma immediate:word st 21386=NpcNextImm.immediate x.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 assert (J:NpcNextImm.enabled x=true).
 { destruct (NpcDeepRob.classify _ _ (proj1 B) eq_refl (proj2 B)) as (J&R&D&_).
   unfold NpcNextImm.enabled. rewrite <-J,<-R,<-D. unfold NpcDeepRaw.classify.
   destruct (x mod 128=?99),(x mod 128=?103);reflexivity. }
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N active) as X. fold st i x in X.
 pose proof (NpcNextImm.bus d st H A active) as Y. rewrite X in Y. exact (Y J).
Qed.
Lemma replay (b:bool) : (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 word st (if b then 215215 else 215200)=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Proof.
 intro Op. destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M W].
 fold i x in W. pose proof (proj2 B) as V.
 rewrite W in V,Op |- *. destruct Op as [O|[O ->]];rewrite O in V.
 - destruct (proj1 V eq_refl) as [F0 G]. exact (PipelineOperandReference.branch _ _ _ _ L E active M O F0 G b).
 - exact (PipelineOperandReference.jump _ _ _ _ L E active M O (proj2 V eq_refl)).
Qed.
Theorem operands :
 LoadDecode.accepted st=true /\ word st 209152=x /\ word st 21386=NpcNextImm.immediate x /\
 (x mod 128<>111 -> SeqCompare.a st=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x false)) /\
 (x mod 128=99 -> SeqCompare.b st=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x true)).
Proof.
 split;[exact active|]. split;[exact (PipelineZicsrPermit.instruction _ _ _ _ L E N active)|].
 split;[exact immediate|]. split.
 - intro X. apply (replay false). destruct (proj1 B) as [A|[A|A]];auto;contradiction.
 - intro X. exact (replay true (or_introl X)).
Qed.
End Retire.
End PipelineBranchInputs.
