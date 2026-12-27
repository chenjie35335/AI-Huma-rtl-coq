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
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineLoadPending
 HumaDutPipelineWriteConflict HumaDutNpcDeepLdIqLsuConsistent.
From Huma Require Import HumaDutPipelineLoadEqual HumaDutExLoadQueue.
Module PipelineLoadConsensus.
Import NpcDeepLdIqLsuPriority WbRobRetained.
Definition agrees st n:=forall q,0<=q<64 -> NpcDeepLdAg.sent st q=true ->
 LdOwnerRead.index st q=Z.of_nat n -> NpcDeepLdKeep.state st q=9 ->
 ~PipelineLoadEqual.different st q.
Theorem equivalent init env s h p n v z:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n v z ->
 (NpcDeepLdIqLsuConsistent.permitted (fst(s p)) n <-> agrees (fst(s p)) n).
Proof.
 intros L N T M.
 assert (H:forall q,0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
   (NpcDeepLdIqLsuConsistent.uniform (fst(s p)) q <-> ~PipelineLoadEqual.different (fst(s p)) q)).
 { intros q Q S0 X B.
   pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N T M)) as P.
   pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ S0)) X)) as F.
   pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
   destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ K ltac:(intros u b H;apply N;lia) P Q S0 B F) as [j [-> Y]].
   apply PipelineLoadEqual.equal.
   intros r W. unfold inputs in W. apply filter_In in W as [I D].
   pose proof (PipelineLoadPending.prior _ _ _ _ L j q ltac:(lia) Q S0 B) as J.
   exact (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ K Q I D Y
     (PipelineLoadUnique.unique _ _ _ _ _ (DutEdge.previous _ _ _ _ K)
      (PipelineLoadPending.exclusive _ _ _ _ L N j q ltac:(lia)))).
 }
 split;intros A q Q S0 X B;[apply (proj1 (H q Q S0 X B))|apply (proj2 (H q Q S0 X B))];exact (A q Q S0 X B).
Qed.
End PipelineLoadConsensus.
