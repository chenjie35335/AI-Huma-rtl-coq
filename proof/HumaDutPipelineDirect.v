From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutSlots HumaDutFrame HumaDutPriority HumaDutEdge
 HumaDutPipelineWidth HumaDutPipelineStore HumaDutPipelineIntegerReport HumaDutStqFastTypeQNoA
 HumaDutOrdinaryEntry HumaDutStqProtocol HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrEvent HumaDutChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutGprPositiveLookup.

From Huma Require Import HumaDutBus HumaDutFaultPage HumaDutFaultStore HumaDutFaultArithmetic
 HumaDutFaultData HumaDutPtwNextLineRecords HumaDutNpcFetch HumaDutPipelineWalk
 HumaDutPipelineNormal HumaDutKnownMismatch HumaDutStqStaMode HumaDutWalkNextGate HumaDutReadRoute
 HumaDutIrqWinner HumaDutMoveRoute.
From coqutil.Z Require Import BitOps.
Module PipelineDirect.
Import Bus.
Definition direct old := PipelineWalk.bare old \/ word old 235493=3.
Definition entry old := word old 89879=0 /\ IrqWinner.admits old /\ direct old.
Definition free s j i x :=
 bitSlice x 7 12=0 \/
 ((x mod 128=19 -> bitSlice x 15 20=0 \/ (bitSlice x 12 15=0 /\ MoveRoute.marker s j i=1)) /\
  (x mod 128=51 -> bitSlice x 15 20=0 /\ bitSlice x 20 25=0)).
Lemma independent s j i x : free s j i x -> PipelineIntegerReport.sources s j i x.
Proof.
 intros [Z|[Imm Op]] NZ;[contradiction|]. split.
 - intros I A M. destruct (Imm I) as [Z|[F B]];[contradiction|exact (False_rect _ (M F B))].
 - intros O [A|A];destruct (Op O);contradiction.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis B:entry old.
Lemma off : PtwLineRecords.enabled old=false.
Proof.
 unfold PtwLineRecords.enabled. destruct (proj2 (proj2 B)) as [A|M].
 - unfold PipelineWalk.bare in A. now rewrite A.
 - now rewrite M,andb_false_r.
Qed.
Lemma fetched : NpcFetch.fetched st=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (proj2 (PtwLineRecords.capture _ _ _ _ L))) as U.
 change (WalkGate.enabled_i st=PtwLineRecords.enabled old) in U.
 unfold NpcFetch.fetched,NpcFetch.vm.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (WalkGate.satp_bits d st H))),U,off. reflexivity.
Qed.
Lemma translation : (PipelineWalk.access x -> StqStaMode.direct old=true) ->
 FrontTranslation.memory env s j.
Proof.
 intro D. destruct (proj2 (proj2 B)) as [A|M].
 - exact (PipelineWalk.bypass _ _ _ _ L E N A).
 - exact (PipelineWalk.machine _ _ _ _ L E N M D).
Qed.
Lemma clear : GprPositiveLookup.encoding x -> OrdinaryEntry.clear old st.
Proof.
 intro K. destruct B as [F [I _]].
 pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as IRQ.
 refine (conj F (conj I (FaultArithmetic.clear _ _ _ _ L E IRQ fetched _))).
 rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact K.
Qed.
Lemma check : PipelineNormal.request env s j i x -> OrdinaryEntry.clear old st ->
 (PipelineWalk.access x -> StqStaMode.direct old=true) ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros R C D. rewrite <-KnownMismatch.seip_iff.
 exact (PipelineNormal.checker _ _ _ _ L E N C R (translation D)).
Qed.
Theorem arithmetic : GprPositiveLookup.encoding x ->
 PipelineIntegerReport.distinct_sources s j i x \/ free s j i x ->
 (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros K R. apply check.
 - left. apply PipelineIntegerReport.base;[exact K|].
   destruct R as [D|D];[apply PipelineIntegerReport.share|apply independent];exact D.
 - exact (clear K).
 - intros [A|A];destruct K as [O|[O|[[O _]|[O _]]]];congruence.
Qed.
Theorem priority : GprPositiveLookup.encoding x ->
 (forall n,(17<=n<=24 \/ 62<=n<=70)%nat ->
  ((69<=n)%nat -> PipelineIntegerReport.distinct_sources s j i x \/ free s j i x) ->
  PhysicalEvent.passes st n).
Proof.
 intros K n R Sources. destruct (le_dec n 68) as [Small|Large].
 - exact (PipelineIntegerReport.controls _ _ _ _ L N E (clear K) K n ltac:(lia)).
 - refine (PipelineIntegerReport.priority_clear _ _ _ _ L N E _ (clear K) n R).
   apply PipelineIntegerReport.base;[exact K|].
   destruct (Sources ltac:(lia)) as [D|D];[apply PipelineIntegerReport.share|apply independent];exact D.
Qed.
Lemma data_bare : PipelineWalk.bare old -> StqStaMode.direct old=true.
Proof.
 change ((bitSlice (word old 235481) 31 32=?1)=false ->
 ((StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege =? 3) ||
 negb (bitSlice (word old 235481) 31 32=?1)) = true).
 intro A. rewrite A,orb_true_r. reflexivity.
Qed.
Lemma data_off : StqStaMode.direct old=true -> FaultData.permitted st=true.
Proof.
 intro Dir. unfold FaultData.permitted. fold st.
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   rewrite <- (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))).
   unfold st. rewrite (StqStaMode.synced _ _ _ _ L). fold old. rewrite Dir,andb_false_r. reflexivity.
Qed.
Theorem store_fault : StqProtocol.stores (LoadHistory.key x)=true ->
 StqStaMode.direct old=true -> (word st 99521=0 <-> FaultData.aligned st).
Proof.
 intros Store Dir.
 destruct B as [F [A _]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) (translation (fun _=>Dir)))))) as Tr.
 pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F A)) as IRQ.
 unfold x,i in Store. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in Store.
 pose proof (FaultPage.accepted _ _ _ _ L E Tr) as X. fold st old i in X.
 rewrite fetched in X. apply eq_sym in X. apply negb_true_iff in X.
 unfold st. rewrite (FaultStore.clear _ _ _ _ L E Tr IRQ Store).
 unfold FaultStore.safe. fold old st i. rewrite X,(data_off Dir). tauto.
Qed.
Theorem store : StqProtocol.stores (LoadHistory.key x)=true ->
 PipelineStore.inputs env s j i x -> StqStaMode.direct old=true ->
 FaultData.aligned st -> (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof.
 intros Store D Dir Al. apply check;[right;right;exact (conj Store D)| |exact (fun _=>Dir)].
 exact (conj (proj1 B) (conj (proj1 (proj2 B)) (proj2 (store_fault Store Dir) Al))).
Qed.
Theorem store_bare : StqProtocol.stores (LoadHistory.key x)=true ->
 PipelineStore.inputs env s j i x -> PipelineWalk.bare old ->
 FaultData.aligned st -> (PhysicalChecker.checked st <-> ~KnownMismatch.seip env s j i).
Proof. intros K D A. exact (store K D (data_bare A)). Qed.
End Step.
End PipelineDirect.
