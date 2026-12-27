From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutCapture.
Import Bus Capture.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadHistory.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutGprOrigin HumaDutCsrIrq HumaDutStqProtocol HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutSqNextReplay HumaDutLdStep HumaDutLdEnable
 HumaDutLdRefine HumaDutLoadTrace HumaDutCapture3.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutPipelineStore
 HumaDutPipelineAddress HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutSharedIssue HumaDutStqFastTypeQNoA
 HumaDutStqFastTypeStore HumaDutStqFastTypeNormal HumaDutStqFastTypeQBHeldChecker
 HumaDutStoreRetirement HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutIrqExact HumaDutFaultData.
Module PipelineStorePorts.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis V:PipelineFetchReport.accepts old i=true.
Hypothesis A:FaultData.aligned st.
Hypothesis D:FaultData.permitted st=true.
Lemma clear : OrdinaryEntry.clear old st.
Proof.
 apply (PipelineFetchReport.clear25 _ _ _ _ L E F I).
 exact (proj2 (PipelineFetchReport.store25 _ _ _ _ L E N F I K) (conj V (conj A D))).
Qed.
Lemma arbitration : CsrIrq.arbitration old st.
Proof.
 split;[exact (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)|].
 intro. pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 unfold LdEnable.trap in T. apply orb_false_iff in T as [_ W].
 unfold flag. rewrite (proj2 (proj2 clear)). exact W.
Qed.
Lemma decoded : MatchReplay.dispatched s j i=x /\ Npc.ty old i=6.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 pose proof (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N))) as U.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L B E U) as Y. fold x in Y.
 split;[exact Y|].
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 pose proof (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ i L B E T U)) as Z.
 rewrite Y in Z. unfold old. rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)).
 exact (proj2 Z (StqFastTypeStore.store_opcode _ K)).
Qed.
Theorem next : PhysicalEvent.passes st 24.
Proof.
 refine (Sequential.property24 _ _ _ _ L _). intro.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i P R)) as B.
 split.
 - refine (conj (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) (conj (proj2 (proj2 clear)) (conj F (conj _ B)))).
   change (Npc.ctl old i=false). unfold Npc.ctl. rewrite (proj2 decoded). reflexivity.
 - apply Sequential.noncontrol. rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
   exact (StqFastTypeStore.store_opcode _ K).
Qed.
Theorem no_load n : In n [17;19;20]%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. refine (LoadHistory.trace _ _ _ _ L _ n B). intro.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 destruct (LoadTrace.columns st i J) as [X [Y Z]].
 change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
 unfold st in *. rewrite <- X, <- Y, <- Z, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
   (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
 refine (LdRefine.on_trace _ _ _ _ L E arbitration _). intro.
 unfold LdStep.normal,LdStep.instruction.
 assert (Ty:LdEnable.kind old i=6) by exact (proj2 decoded).
 fold old i. rewrite Ty,(FetchLine.previous _ _ _ _ _ L J),
  (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J).
 unfold i. rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
 split;[exact (eq_sym (proj2 (StoreRetirement.opcode _ K)))|discriminate].
Qed.
Theorem data : bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x ->
 PhysicalEvent.passes st 23.
Proof.
 intros [Zero|U].
 - apply (PipelineWidth.zero23 _ _ _ _ L N). intro. exact (conj arbitration (fun _=>Zero)).
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
   apply (StqFastTypeQBHeldChecker.checker23 _ _ _ _ L Plain (FrontRetired.pending _ _ _ _ P Plain)).
   intro. split;[exact arbitration|]. split;[exact (proj1 (PipelineWidth.instruction _ _ _ _ L N E))|].
   intro. rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
   exact (PipelineStore.replay _ _ _ _ _ _ L E (proj1 (Slots.on_trace _ _ _ _ L)) Plain (proj1 decoded) U).
Qed.
Theorem priority n : (17<=n<=24 \/ 62<=n<=70)%nat ->
 (n=21%nat -> PipelineAddress.response_ok env s j i) ->
 (n=23%nat -> bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 intros R Address Data.
 destruct (Nat.eq_dec n 21) as [->|J].
 - apply (PipelineAddress.checker21 _ _ _ _ L N). intro.
   exact (conj arbitration (fun _=>Address eq_refl)).
 - destruct (Nat.eq_dec n 23) as [->|M];[exact (data (Data eq_refl))|].
   destruct (Nat.eq_dec n 24) as [->|O];[exact next|].
   destruct (Nat.eq_dec n 18) as [->|P].
   + exact (PipelineFetchReport.store _ _ _ _ L E N F I 18 K V A D ltac:(lia) ltac:(intros;lia)).
   + destruct (Nat.eq_dec n 22) as [->|Q].
     * exact (PipelineWidth.checker22 _ _ _ _ L N (fun _=>arbitration)).
     * destruct (le_dec 62 n) as [G|G].
       -- exact (PipelineFetchReport.store _ _ _ _ L E N F I n K V A D R ltac:(intros;lia)).
       -- apply no_load. cbn. lia.
Qed.
End Report.
End PipelineStorePorts.
