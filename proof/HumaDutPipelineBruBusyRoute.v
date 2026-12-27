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
From Huma Require Import HumaDutPipelineBranchRoute HumaDutPipelineBruBusyRead
 HumaDutPipelineStoreBoth HumaDutPipelineStoreWindow.
Module PipelineBruBusyRoute.
Definition conflicts env (s:nat->IFF) j i x :=
 forall k l, NpcDeepRecord.source s j (fst(s j)) i (S k) l ->
 forall t m,WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l ->
 forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 0<snd v<128 -> PipelineStoreBoth.pending env s t (snd v) k.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis S0:PipelineBranch.supported x.
Theorem history : conflicts env s j i x -> PipelineFlow.route env s j i.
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
 { intros b Op. refine (eq_trans _ (eq_sym (PipelineBranchRoute.reference _ _ _ _ L E N C S0 b Op))). fold old i x. specialize (D k l O t m A Path b Op).
   rewrite X in Op,D,Y |- *.
   exact (PipelineBruBusyRead.sampled init env s j i t m k l b L E N0 A Path ltac:(lia) Run F Y Op D). }
 split.
 - intro Br. pose proof (Read false (or_introl Br)) as A1. pose proof (Read true (or_introl Br)) as B1.
   change (NpcDeepRelay.x (fst(s k)) l=SeqCompare.a st) in A1.
   change (NpcDeepRelay.y (fst(s k)) l=SeqCompare.b st) in B1.
   cbv zeta. fold st. now rewrite A1,B1.
 - intro Jump. exact (Read false (or_intror (conj Jump eq_refl))).
Qed.
Theorem route : PipelineStoreWindow.quiet s j -> PipelineFlow.route env s j i.
Proof.
 intros Q. apply history. intros k l O t m A Path b Op v V.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T _].
 destruct (PipelineBranch.classify _ _ _ _ L E N T (proj1 S0)) as [_ Ctrl].
 pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O) as B.
 exact (PipelineStoreWindow.both _ _ _ _ L t (snd v) k N0 Q ltac:(lia)).
Qed.
Theorem next : PipelineStoreWindow.quiet s j -> PhysicalEvent.passes st 24.
Proof. intro D. exact (PipelineFlow.next _ _ _ _ L E (route D)). Qed.
Theorem priority n : PipelineStoreWindow.quiet s j -> (17<=n<=24 \/ 62<=n<=70)%nat ->
 PhysicalEvent.passes st n.
Proof. intro D. exact (PipelineFlow.priority _ _ _ _ L E n (route D)). Qed.
Theorem checker : PipelineStoreWindow.quiet s j ->
 FrontTranslation.memory env s j -> CsrPathExact.required env s j i ->
 PhysicalChecker.checked st.
Proof.
 intros D M R. exact (PipelineFlow.checker _ _ _ _ L E (conj (route D) (conj M R))).
Qed.
End Control.
End PipelineBruBusyRoute.
