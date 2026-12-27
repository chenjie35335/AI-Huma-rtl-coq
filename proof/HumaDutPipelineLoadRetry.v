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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutPipelineWriteIndex HumaDutStqFastTypeQPlain HumaDutExLoadQueue HumaDutWbRobRetained
 HumaDutStateNextProducer HumaDutCsrPathIqLoadResult HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineWriteCollision HumaDutPipelineWriteEvidence
 HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
Module PipelineLoadRetry.
Definition conditions (s:nat->IFF) p n :=
 forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 PipelineLoadUnique.single (fst(s j)) q /\
 ~PipelineWriteCollision.replayed (fst(s j)) (fst(s(S j))) q.
Theorem reduce init env s h p n:
 DutTrace.legal init env s h -> (p<=h)%nat ->
 conditions s p n -> PipelineLoadUnique.conditions s p n.
Proof.
 intros L T C j q J Q V I B.
 destruct (C j q J Q V I B) as [U R].
 split;[exact U|]. intro A.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as K.
 destruct (PipelineWriteCollision.both _ _ _ _ _ K A) as [(i&D&E&F&G)|Y];[|contradiction].
 exact (PipelineLoadUnique.unique _ _ _ _ _ K U i D E F G).
Qed.
End PipelineLoadRetry.

