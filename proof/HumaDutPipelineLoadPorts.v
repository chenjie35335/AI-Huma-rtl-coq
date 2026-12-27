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

From Huma Require Import HumaDutGprOrigin HumaDutCsrIrq HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutSqNextReplay HumaDutLdStep HumaDutLdEnable
 HumaDutLdRefine HumaDutLoadTrace HumaDutCapture3.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutFrontRetired
 HumaDutFrontTranslation HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit
 HumaDutSharedIssue HumaDutStqFastTypeQNoA HumaDutStqFastTypeStore HumaDutStqFastTypeNormal
 HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutIrqExact HumaDutFaultData.
From Huma Require Import HumaDutEdgeRetire HumaDutLoadFetch.
From Huma Require Import HumaDutLoadDecode HumaDutFrame HumaDutLdStep.
From Huma Require Import HumaDutPipelineEnable.
From Huma Require Import HumaDutPipelineSv32Load HumaDutSeqFetch HumaDutLdTrace.
Module PipelineLoadPorts.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Hypothesis V:PipelineFetchReport.accepts old i=true.
Hypothesis A:FaultData.aligned st.
Hypothesis D:PipelineSv32Load.permit old i=true.
Lemma clear : OrdinaryEntry.clear old st.
Proof.
 apply (PipelineFetchReport.clear25 _ _ _ _ L E F I).
 exact (proj2 (PipelineSv32Load.load25 _ _ _ _ L E N F I K) (conj V (conj A D))).
Qed.
Lemma arbitration : CsrIrq.arbitration old st.
Proof.
 split;[exact (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)|].
 intro. pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 unfold LdEnable.trap in T. apply orb_false_iff in T as [_ W].
 unfold flag. rewrite (proj2 (proj2 clear)). exact W.
Qed.
Lemma decoded : MatchReplay.dispatched s j i=x /\ Npc.ty old i=5.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 pose proof (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N))) as U.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L B E U) as Y. fold x in Y.
 split;[exact Y|].
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 pose proof (proj2 (StqFastTypeNormal.exact_codes _ _ _ _ i L B E T U)) as Z.
 rewrite Y in Z. unfold old. rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)).
 exact (proj2 Z (StqFastTypeStore.load_opcode _ K)).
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
 - rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
   assert (D0:LoadHistory.opcode x=x mod 128).
   { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
   unfold SeqFetch.ordinary. fold i x. rewrite D0,(StqFastTypeStore.load_opcode _ K). split;[intros ->;discriminate|].
   split;[intros ->;discriminate|]. repeat split;discriminate.
Qed.
Theorem disabled : PhysicalEvent.passes st 18.
Proof.
 apply (PipelineEnable.checker18 _ _ _ _ L N). intro. split;[exact arbitration|].
 intro. left. unfold PipelineEnable.other. fold i x.
 rewrite (StqFastTypeStore.load_opcode _ K). split;discriminate.
Qed.
Lemma enabled : LoadDecode.enabled st=true /\ LoadHistory.fire st i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (LdStep.fire d st H old i Act arbitration (LdRefine.reference _ _ _ _ L Act)) as Y.
 unfold old in Y.  rewrite (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) in Y.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 assert (U:LdStep.instruction st i=LoadHistory.key x).
 { unfold LdStep.instruction,st,i. rewrite (FetchLine.previous _ _ _ _ _ L J),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J).
   rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). reflexivity. }
 rewrite U,K in Y. split;[|exact Y].
 unfold LoadHistory.fire in Y.
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as R. fold st i in R.
 unfold LoadDecode.enabled,LoadDecode.load,hit. rewrite LoadHistory.canonical,R.
 destruct (LoadDecode.accepted st);[exact Y|discriminate].
Qed.
Theorem checker17 : PhysicalEvent.passes st 17.
Proof.
 refine (LoadTrace.activate _ _ _ _ 17%nat L ltac:(lia) _). intros d H Act.
 destruct (Slots.on_trace _ _ _ _ L) as [J Route].
 refine (LoadTrace.valid d st H i Act J Route _).
 rewrite (proj1 enabled), <- (proj1 (LoadTrace.columns st i J)).
 unfold st. rewrite (Capture.previous _ _ _ _ _ _ _ L ld_en_ff).
 pose proof (LdTrace.retired _ _ _ _ L E) as U. fold old i in U.
 fold old. rewrite U.
 assert (Ty:LdEnable.kind old i=5) by exact (proj2 decoded).
 rewrite Ty. unfold old. rewrite (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)). reflexivity.
Qed.
End Report.
End PipelineLoadPorts.
