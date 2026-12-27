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
Module PipelineBranchRoute.
Definition inputs (s:nat->IFF) j i x :=
 forall k l, NpcDeepRecord.source s j (fst(s j)) i (S k) l ->
 forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 PipelineSourceValue.ready s j i k x b.
Definition wake (s:nat->IFF) j i x :=
 forall k l, NpcDeepRecord.source s j (fst(s j)) i (S k) l ->
 forall t m,WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l ->
 forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 PipelineWakeSource.ready s j i t k x b.
Definition identical (s:nat->IFF) j i x :=
 x mod 128=99 /\
 PipelineRegisterReference.version (fst(s j)) j i x true=
 PipelineRegisterReference.version (fst(s j)) j i x false.
Lemma diagonal f a b : NpcDeepDecision.test f a a=NpcDeepDecision.test f b b.
Proof. unfold NpcDeepDecision.test. now rewrite !Z.eqb_refl,!Z.ltb_irrefl. Qed.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis S0:PipelineBranch.supported x.
Lemma reference (b:bool) : (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 word st (if b then 215215 else 215200)=StqDataVersion.fetch s (PipelineRegisterReference.version old j i x b).
Proof.
 intro Op. destruct (OrdinaryEntry.quiet _ _ _ _ L E (proj1 C) (proj1 (proj2 C))) as [_ IRQ].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Active.
 assert (Acc:LoadDecode.accepted st=true).
 { unfold LoadDecode.accepted,flag. fold st in IRQ.
   rewrite IRQ,(NpcFetch.normal_fetch d st H Active IRQ (proj2 (proj2 C))). reflexivity. }
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M W].
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)
   (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ (DutEdge.previous _ _ _ _ L) N)))) as X.
 fold x in X. pose proof (proj2 S0) as V.
 rewrite X in V,Op |- *. destruct Op as [O|[O ->]];rewrite O in V.
 - destruct (proj1 V eq_refl) as [F G]. exact (PipelineOperandReference.branch _ _ _ _ L E Acc M O F G b).
 - exact (PipelineOperandReference.jump _ _ _ _ L E Acc M O (proj2 V eq_refl)).
Qed.
Theorem history : wake s j i x -> PipelineFlow.route env s j i.
Proof.
 intros D. refine (conj N (conj C (conj S0 _))). intros _ k l O _ _.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T _].
 destruct (PipelineBranch.classify _ _ _ _ L E N T (proj1 S0)) as [_ Ctrl].
 pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O) as B.
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T (proj1 S0) O)
   as (t&m&A&Path&Run&Z&X&Y). fold i x in X,Y,Z.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (GprPositive.no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 fold i in F. rewrite Z in F.
 assert (Read:forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
   PipelineBranchPorts.value (fst(s k)) l b=word st (if b then 215215 else 215200)).
 { intros b Op. rewrite (reference b Op). specialize (D k l O t m A Path b Op).
   rewrite X in Op,D,Y |- *.
   exact (PipelineBranchSample.sampled init env s j i t m k l b L E N A Path ltac:(lia) Run F Y Op D). }
 split.
 - intro Br. pose proof (Read false (or_introl Br)) as A1. pose proof (Read true (or_introl Br)) as B1.
   change (NpcDeepRelay.x (fst(s k)) l=SeqCompare.a st) in A1.
   change (NpcDeepRelay.y (fst(s k)) l=SeqCompare.b st) in B1.
   cbv zeta. fold st. now rewrite A1,B1.
 - intro Jump. exact (Read false (or_intror (conj Jump eq_refl))).
Qed.
Theorem alias : identical s j i x -> PipelineFlow.route env s j i.
Proof.
 intros [Br Eq]. refine (conj N (conj C (conj S0 _))). intros _ k l O _ _.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T _].
 destruct (PipelineBranch.classify _ _ _ _ L E N T (proj1 S0)) as [_ Ctrl].
 pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O) as B.
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T (proj1 S0) O)
   as (t&m&A&Path&Run&Z&X&Y). fold i x in X,Y,Z.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (GprPositive.no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 fold i in F. rewrite Z in F.
 assert (Port:forall b:bool,
   let a:=snd (PipelineRegisterReference.version old j i x b) in
   PipelineBranchPorts.value (fst(s k)) l b=
    (if a=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s k)) a)).
 { intro b. unfold old. rewrite X in Br,Y |- *.
   exact (proj2 (PipelineBranchSample.physical init env s j i t m k l b L E N A Path ltac:(lia) Run F Y (or_introl Br))). }
 pose proof (Port false) as A1. pose proof (Port true) as A2. cbv zeta in A1,A2.
 fold old in Eq. rewrite Eq in A2.
 assert (Ex:NpcDeepRelay.y (fst(s k)) l=NpcDeepRelay.x (fst(s k)) l) by exact (eq_trans A2 (eq_sym A1)).
 pose proof (reference true (or_introl Br)) as V. rewrite Eq in V.
 assert (Ref:SeqCompare.b st=SeqCompare.a st) by exact (eq_trans V (eq_sym (reference false (or_introl Br)))).
 split;[|intro Jump;fold i x in Jump;congruence]. intros _. cbv zeta. fold st. rewrite Ex,Ref. apply diagonal.
Qed.
Theorem same_register : x mod 128=99 -> bitSlice x 15 20=bitSlice x 20 25 ->
 PipelineFlow.route env s j i.
Proof. intros B A. apply alias. exact (conj B (PipelineSymmetry.same _ _ _ _ A)). Qed.
Theorem same_priority : x mod 128=99 -> bitSlice x 15 20=bitSlice x 20 25 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros B A n R. exact (PipelineFlow.priority _ _ _ _ L E n (same_register B A) R).
Qed.
Theorem broadcast : wake s j i x -> PhysicalEvent.passes st 24.
Proof. intro D. exact (PipelineFlow.next _ _ _ _ L E (history D)). Qed.
Theorem route : inputs s j i x -> PipelineFlow.route env s j i.
Proof.
 intros D. apply history. intros k l O t m A Path b Op.
 exact (PipelineWakeSource.direct _ _ _ t _ _ _ (D k l O b Op)).
Qed.
Theorem next : inputs s j i x -> PhysicalEvent.passes st 24.
Proof. intro D. exact (PipelineFlow.next _ _ _ _ L E (route D)). Qed.
Theorem priority n : inputs s j i x -> (17<=n<=24 \/ 62<=n<=70)%nat ->
 PhysicalEvent.passes st n.
Proof. intro D. exact (PipelineFlow.priority _ _ _ _ L E n (route D)). Qed.
Theorem checker : inputs s j i x ->
 FrontTranslation.memory env s j -> CsrPathExact.required env s j i ->
 PhysicalChecker.checked st.
Proof.
 intros D M R. exact (PipelineFlow.checker _ _ _ _ L E (conj (route D) (conj M R))).
Qed.
Lemma zero : bitSlice x 15 20=0 -> (x mod 128=99 -> bitSlice x 20 25=0) -> inputs s j i x.
Proof.
 intros A B k l O b Op V.
 unfold PipelineRegisterReference.version,AddMove.version,StqDataVersion.rs2 in V.
 destruct b.
 - rewrite (B ltac:(destruct Op as [P|[_ P]];[exact P|discriminate])) in V. cbn in V;lia.
 - rewrite A in V. cbn in V;lia.
Qed.
Theorem zero_next : bitSlice x 15 20=0 -> (x mod 128=99 -> bitSlice x 20 25=0) ->
 PhysicalEvent.passes st 24.
Proof. intros A B. exact (next (zero A B)). Qed.
End Control.
End PipelineBranchRoute.
