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

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbQuiet
 HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutStqTrace HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbLdClash HumaDutNpcDeepStaTlbLdLive
 HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutStqFastTypeQPlain
 HumaDutNpc HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutNpcDeepStaTlbCollision.
From Huma Require Import HumaDutNpcDeepStaTlbLdSafe HumaDutNpcDeepStaTlbDistinct.
Module NpcDeepStaTlbClosed.
Import NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Theorem protected_slot init env s j i a b m p k n:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> NpcDeepStaTlbLdSafe.separate s j i k n.
Proof.
 intros L E N B M R. pose proof (proj1 M) as A.
 assert (Y:forall t l,(a<t<j)%nat -> (l<3)%nat ->
   NpcDeepStaTlbCollision.different (fst(s t)) (qid s j i) (rob s j i) l).
 { intros t l T I V X Z. exact (X (NpcDeepStaTlbDistinct.same _ _ _ _ _ _ _ t l L E N B T I V Z)). }
 split;[intros l I|intros t T l I];apply Y;lia.
Qed.
Theorem translated init env s j i a b m p k n:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> Npc.ty (fst(s j)) i=6 ->
 span env s j i a b -> last (sta env s j i) a j m p ->
 (S m<=k<j)%nat -> selected env s j i k n ->
 NpcDeepStaTlbRetire.translated s j i k n.
Proof.
 intros L E N Y B M R U.
 apply (NpcDeepStaTlbLdSafe.reduce _ _ _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N Y B M R U).
 intro F. right;right. exact (protected_slot _ _ _ _ _ _ _ _ _ _ _ L E N B M R).
Qed.
End NpcDeepStaTlbClosed.
