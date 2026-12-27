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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStoreSingle HumaDutFetchLine HumaDutCsrEvent HumaDutSequential
 HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutSharedIssue
 HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqProtocol.
From Huma Require Import HumaDutNpcDeepTagUnited HumaDutStqFastTypeAlu HumaDutStqFastTypeNormal
 HumaDutStqFastTypeStore HumaDutSqNextReplay HumaDutCommitNoFlush HumaDutLoadHistory HumaDutBus.
From Huma Require Import HumaDutPipelineRob HumaDutStqFastTypeLink HumaDutGprOriginCommit
 HumaDutStqFastTypeQNoAVector HumaDutNpc HumaDutRetire.
From Huma Require Import HumaDutNpcDeepLdControl HumaDutNpcDeepPartGeneration
 HumaDutRobDonePhysical HumaDutNpcDeepJointIsolation HumaDutLdOwnerLive.
Module PipelineLoad.
Theorem isolation init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 NpcDeepLdControl.local s j ->
 Priority.event (env j) (env (S j)) (fst(s j)) i -> Npc.ctl (fst(s j)) i=true ->
 NpcDeepJointIsolation.partial s j (RobPhysical.index (fst(s j)) i) /\
 (forall m b l,(m<j)%nat -> (b<8)%nat -> (l<16)%nat -> LdOwnerLive.agreement s m b l).
Proof.
 intros L N H E C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (SharedIssue.derive _ _ _ _ P (FrontRetired.history _ _ _ _ P N)) as X.
 split.
 - exact (NpcDeepPartGeneration.reduce _ _ _ _ _ L E C (proj1 (proj2 X))
    (NpcDeepLdControl.fresh _ _ _ _ _ P H)).
 - intros. eapply NpcDeepLdControl.agreement; eassumption.
Qed.
End PipelineLoad.
