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
From Huma Require Import HumaDutCsrIrq HumaDutStqTrace.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaStore.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaWitness.
From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqStaHistory.

From Huma Require Import HumaDutStqFastTypeQBSingleFinal HumaDutStoreSingle HumaDutStqFastSingle
 HumaDutStqFastOutputs HumaDutStqFastCode HumaDutFetchLine HumaDutLoadFetch HumaDutCsrEvent
 HumaDutUpstream HumaDutSequential HumaDutMatchSource HumaDutMemStep HumaDutChecker HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBSingleChecker HumaDutStqFastTypeQNoA
 HumaDutFrontRetired HumaDutSharedIssue HumaDutMatchRobPath HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQBDChecker HumaDutStqFastTypeQBDFinal HumaDutStqProtocol.
From Huma Require Import HumaDutGprOriginCommit HumaDutGprSplit.
From Huma Require Import HumaDutStqFastTypeQBFChecker HumaDutStqFastTypeQBFReplay.
From Huma Require Import HumaDutPipelineWidth HumaDutGprPermit.
Module PipelineNoWrite.
Theorem checked init env s j :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in
 let op:=GprOriginMatch.insn (GprOrigin.source s j i) mod 128 in
 (Priority.event (env j) (env (S j)) old i -> op=35 \/ op=99) ->
 forall n,(62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros L N i old op K n R. destruct (le_dec n 66) as [B|B].
 - exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia)).
 - refine (Sequential.no_rd _ _ _ _ n L ltac:(lia) _). intro E.
   pose proof (K E) as O. split.
   + rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact O.
   + intros _. fold i. rewrite (GprPermit.no_write _ _ _ _ _ (DutEdge.previous _ _ _ _ L) O). discriminate.
Qed.
End PipelineNoWrite.
