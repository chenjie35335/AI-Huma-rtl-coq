From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdSample HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutStqWrite HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.
Import NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import StqWrite LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutWbRobNonzero.

Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadLast HumaDutExLoadResolve.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadOrigin HumaDutExLoadObserver.

From Huma Require Import HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgLatch HumaDutPipelineAgPacket
 HumaDutPipelineLoadPaAccept HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutExLoadAgIssue
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdAg HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutLdOwnerRead HumaDutWbRobGeneration HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutLdOwnerUpdate HumaDutWbRobEdge.
Module PipelineLoadBareAge.
Lemma alloc init env s j n t m k q:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m -> (S t<k<j)%nat ->
 0<=q<64 -> NpcDeepLdAg.sent (fst(s k)) q=true -> LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 LdOwnerUpdate.allocated (fst(s(S t))) q=true.
Proof.
 intros L B O T Q Sent E.
 assert (Iso:NpcDeepLdIqUnique.isolated s j).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 destruct (generation _ _ _ _ q k n L ltac:(lia) Q Active (proj1 (andb_prop _ _ Sent)) E) as (r&W&Live&U).
 pose proof (proj2 (allocation _ _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) Q W E)) as Alloc.
 destruct (proj1 (proj1 (WbRobGeneration.packet _ _ _ _ _ _ _ L O))) as [_ [A R]].
 unfold WbRobOwner.allocated in A. destruct W as [V [_ [X _]]].
 destruct (Nat.lt_trichotomy r (S t)) as [D|[->|D]];[|exact X|].
 - rewrite (U (S t) ltac:(lia)) in A. discriminate A.
 - rewrite (R r ltac:(lia)) in Alloc. discriminate Alloc.
Qed.
End PipelineLoadBareAge.
