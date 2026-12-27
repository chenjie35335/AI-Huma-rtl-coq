From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer HumaDutCsrPathIqLoadResult
 HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineL1Rank HumaDutPipelineL1Slots HumaDutPipelineL1Unique
 HumaDutPipelineWriteEvidence HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
Module PipelineLoadUnique.
Import NpcDeepLdIqLsuPriority WbRobRetained NpcDeepLdIqLsuPairs.
(* Only inspect accepted sources for this particular row. An unrelated
   duplicate in a different LDQ entry need not be ruled out. *)
Definition origin st q u := (u<8)%nat /\ pick st 1 (PipelineL1Rank.active u)=1 /\
 word st (PipelineL1Slots.packet u)=q.
Definition single st q := forall u v,origin st q u -> origin st q v -> u=v.
Lemma separated st : PipelineL1Unique.separate st -> PipelineL1Unique.distinct st ->
 PipelineL1Unique.cross st -> forall q,single st q.
Proof.
 intros A R C q p r [P [B X]] [Q [D Y]].
 destruct (Nat.eq_dec p r);[assumption|]. exfalso.
 destruct (lt_dec p 4),(lt_dec r 4).
 - destruct (PipelineL1Unique.agu st p ltac:(lia) B), (PipelineL1Unique.agu st r ltac:(lia) D).
   apply (A p r);try lia;try assumption;congruence.
 - destruct (PipelineL1Unique.agu st p ltac:(lia) B), (PipelineL1Unique.rp st r ltac:(lia) D).
   apply (C p (r-4)%nat);try lia;try assumption;congruence.
 - destruct (PipelineL1Unique.rp st p ltac:(lia) B), (PipelineL1Unique.agu st r ltac:(lia) D).
   apply (C r (p-4)%nat);try lia;try assumption;congruence.
 - destruct (PipelineL1Unique.rp st p ltac:(lia) B), (PipelineL1Unique.rp st r ltac:(lia) D).
   apply (R (p-4)%nat (r-4)%nat);try lia;try assumption;congruence.
Qed.
Lemma unique init env s j q:
 DutTrace.legal init env s (S j) -> single (fst(s j)) q ->
 forall i,(14<=i<18)%nat -> valid (fst(s(S j))) i=true ->
 address (fst(s(S j))) i=q -> ~duplicate (fst(s(S j))) i.
Proof.
 intros L A i I V E (l&U&Ne&Z&Eq).
 destruct (PipelineL1Unique.source _ _ _ _ i L I V) as (p&P&B&M&X).
 destruct (PipelineL1Unique.source _ _ _ _ l L U Z) as (r&Q&D&N&Y).
 assert (p=r) by (apply A;unfold origin;intuition congruence).
 subst r. lia.
Qed.
Lemma resolve init env s j q:
 DutTrace.legal init env s (S(S j)) -> 0<=q<64 -> single (fst(s j)) q ->
 PipelineWriteConflict.duplicate (fst(s(S(S j)))) q ->
 PipelineWriteEvidence.replies (fst(s(S j))) q.
Proof.
 intros L Q S0 D. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 assert (R:~PipelineWriteEvidence.repeated (fst(s(S j))) q).
 { intros (i&I&W&X).
   refine (unique _ _ _ _ _ K S0 i I (active d _ i H I (proj1 W)) _ X).
   rewrite (PipelineWriteEvidence.location _ _ I). exact (proj1 (proj2 W)). }
 destruct (PipelineWriteEvidence.classify d _ q H (PipelineWriteEvidence.previous _ _ _ _ _ L D)) as [Y|[Y|Y]].
 - contradiction.
 - contradiction (R (PipelineWriteWinner.repeat_mixed _ _ _ _ _ K Q Y)).
 - exact Y.
Qed.
Definition conditions (s:nat->IFF) p n :=
 forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 single (fst(s j)) q /\ ~PipelineWriteEvidence.replies (fst(s(S j))) q.
Theorem permitted init env s h p n v z:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 conditions s p n -> NpcDeepLdIqLsuConsistent.permitted (fst(s p)) n.
Proof.
 intros L N T M A q Q S0 X B.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N T M)) as P.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ S0)) X)) as F.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ K ltac:(intros u b H;apply N;lia) P Q S0 B F) as [j [-> Y]].
 destruct (A j q eq_refl Q S0 X B) as [U R].
 apply NpcDeepLdIqLsuConsistent.singleton. unfold supported. destruct (inputs _ _) as [|r [|r' xs]] eqn:E;[reflexivity| |].
 - assert (W:In r (inputs (fst(s(S(S j)))) q)) by (rewrite E;now left).
   unfold inputs in W. apply filter_In in W as [I D].
   exact (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ K Q I D Y (unique _ _ _ _ _ (DutEdge.previous _ _ _ _ K) U)).
 - exfalso. apply R. apply (resolve _ _ _ _ _ K Q U). exists r,r',xs. exact E.
Qed.
End PipelineLoadUnique.
