From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutFetchLine HumaDutCsrEvent HumaDutUpstream HumaDutSequential
 HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutGprOrigin
 HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQBDFinal HumaDutStqProtocol.
From Huma Require Import HumaDutStqFastTypeStore HumaDutLoadHistory HumaDutBus.
From Huma Require Import HumaDutPipelineEnable HumaDutPipelineAddress HumaDutPipelineWidth
 HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeQBDReadAt.
From Huma Require Import HumaDutStqFastTypeQBDControl.
From Huma Require Import HumaDutStqFastTypeQBFReplay.
From Huma Require Import HumaDutStqFastTypeQBHeldPacket.
From Huma Require Import HumaDutIrqPolicy.
From Huma Require Import HumaDutStqFastTypeQBFwdTight.
From Huma Require Import HumaDutStqFastTypeQBHeldControl HumaDutStqFastTypeQBHeldReplay
 HumaDutStqFastTypeQBHeldChecker.
From Huma Require Import HumaDutPipelineSource.
From Huma Require Import HumaDutPipelineQuiet HumaDutPipelineSeed.
From Huma Require Import HumaDutPipelineWakeStore.
Module PipelineStore.
Import StqProtocol PipelineEnable.
Definition source env s j i x :=
 StqFastTypeQBDControl.data env s j i x \/ StqFastTypeQBDReadAt.data env s j i x \/ StqFastTypeQBDFinal.data env s j i x.
Definition supported env s j i x :=
 (PipelineSource.inputs env s j i x \/ PipelineQuiet.inputs env s j i x \/ PipelineSeed.inputs env s j i x \/ PipelineWakeStore.inputs env s j i x) \/ StqFastTypeQBHeldControl.inputs env s j i x \/
 StqFastTypeQBFwdTight.inputs env s j i x \/ StqFastTypeQBFReplay.sources env s j i x \/ source env s j i x.
Definition inputs env s j i x :=
 (PipelineAddress.response_ok env s j i /\ supported env s j i x) \/ StqFastTypeQBHeldPacket.inputs env s j i x.
Lemma data init env s j i x :
 DutTrace.legal init env s j -> (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> source env s j i x -> StqFastTypeQBDFinal.data env s j i x.
Proof.
 intros P I N D [A|[A|A]].
 - exact (StqFastTypeQBDControl.reduce _ _ _ _ _ _ P I N D A).
 - exact (StqFastTypeQBDReadAt.reduce _ _ _ _ _ _ P A).
 - exact A.
Qed.
Lemma replay init env s j i x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> supported env s j i x -> StqFastTypeQBHeldReplay.data env s j i x.
Proof.
 intros L E I N D [W|[H|B]];pose proof (DutEdge.previous _ _ _ _ L) as P.
 - left. destruct W as [W|[Q|[S0|P0]]].
   4:{ right;exact (PipelineWakeStore.issued _ _ _ _ _ _ L E I N D P0). }
   all:left;apply (PipelineSource.reduce _ _ _ _ _ _ P E I N).
   + exact W.
   + exact (PipelineQuiet.reduce _ _ _ _ _ _ L E I Q).
   + exact (PipelineSeed.reduce _ _ _ _ _ _ L E I D S0).
 - left;left;exact H.
 - right. destruct B as [Y|[U|U]].
   + exact (StqFastTypeQBFwdTight.reduce _ _ _ _ _ _ P E I Y).
   + left;exact U.
   + right;exact (data _ _ _ _ _ _ P I N D U).
Qed.
Lemma reduce init env s j i x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> inputs env s j i x -> StqFastTypeQBHeldPacket.inputs env s j i x.
Proof.
 intros P E I N D [[A S0]|U];[left;exact (conj A (replay _ _ _ _ _ _ P E I N D S0))|exact U].
Qed.
Theorem checked init env s j :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in let st:=fst(s(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 (CsrIrq.taken old=false -> StqFastTypeQNoA.rv32im s j /\
 (Priority.event (env j) (env (S j)) old i ->
 CsrIrq.arbitration old st /\
 (LdEnable.trap old=false ->
   other x \/ (stores (LoadHistory.key x)=true /\ Bus.word old 89879=0 /\
   PipelineAddress.response_ok env s j i /\
   (supported env s j i x))))) ->
 PhysicalEvent.passes st 18 /\ PhysicalEvent.passes st 21 /\
 PhysicalEvent.passes st 22 /\ PhysicalEvent.passes st 23.
Proof.
 intros L i old st x Path.
 destruct (CsrIrq.taken old) eqn:T0.
 { split;[|split;[|split]];apply (IrqPolicy.interrupt _ _ _ _ L T0);left;left;lia. }
 destruct (Path eq_refl) as [N K].
 assert (Needed:Priority.event (env j) (env (S j)) old i ->
 CsrIrq.arbitration old st /\ (fires st i=true -> PipelineAddress.response_ok env s j i /\
   (supported env s j i x))).
 { intros E. destruct (K E) as [C R]. split;[exact C|]. intro F.
   pose proof (Upstream.store_fire _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) C) as B.
   fold st old i in B. rewrite B,andb_true_iff,negb_true_iff in F. destruct F as [S0 T].
   destruct (R T) as [[A _]|(_&_&V)];[|exact V].
   exfalso. apply A. unfold x,i. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
   apply StqFastTypeStore.store_opcode. unfold raw_key,st in S0.
   pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
   rewrite (FetchLine.previous _ _ _ _ _ L I),
    (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) in S0. exact S0. }
 split;[|split;[|split]].
 - apply (checker18 _ _ _ _ L N). intro E. destruct (K E) as [C R]. split;[exact C|].
   intro T. destruct (R T) as [A|(V&Y&_)];[left;exact A|right;exact (conj V Y)].
 - apply (PipelineAddress.checker21 _ _ _ _ L N). intro E. destruct (Needed E) as [C D].
   exact (conj C (fun F=>proj1 (D F))).
 - apply (PipelineWidth.checker22 _ _ _ _ L N). intro E. exact (proj1 (K E)).
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
   apply (StqFastTypeQBHeldChecker.checker23 _ _ _ _ L Plain (FrontRetired.pending _ _ _ _ P Plain)).
   intro E. destruct (Needed E) as [C D].
   destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M Ins].
   refine (conj C (conj M _)). intro F. pose proof (proj2 (D F)) as U.
   rewrite <- Ins.
   pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as G.
   pose proof (proj1 (FrontRetired.exact_word _ _ _ _ _ P G)) as W.
   rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in W.
   exact (replay _ _ _ _ _ _ L E (proj1 (Slots.on_trace _ _ _ _ L))
     (StqFastTypeQNoA.plain _ _ _ _ P N) W U).
Qed.
End PipelineStore.
