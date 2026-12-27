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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchExtract HumaDutStqWrite HumaDutWbRobEnqueue
 HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqCount HumaDutGprOpIqRoute HumaDutGprIqLayout
 HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue.

From Huma Require Import HumaDutStqFastTypeQBHeldPlace HumaDutStqFastTypeQBHeldPick.
From Huma Require Import HumaDutStqFastTypeQBHeldDuo HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQPlain HumaDutWbRobFall HumaDutPipelineCoverage HumaDutPipelineJoint HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqInt HumaDutLdOwnerOrigin.
Module PipelineLoadPfExclusive.
Import WbRobRetained StqFastTypeQBHeldDuo.
Theorem only init env s j n h m:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (n<128)%nat -> WbRobNonzero.allocated_lane s j n h m ->
 LdOwnerOrigin.kind_at (fst(s(S h))) m=5 -> ~ WbRobFall.int_hit (fst(s j)) n.
Proof.
 intros L NA N A0 T0 (w&l&r&Q&En&Idx).
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ Q) as (p&J&->&_).
 pose proof (PipelineJoint.sufficient _ _ _ _ L NA (proj1 (PipelineCoverage.combined _ _ _ _ L NA))) as M.
 assert (Pos:(0<j)%nat) by (pose proof (proj1(proj1 A0));lia).
 destruct (NpcDeepLdIqReturn.issued _ _ _ _ _ _ L NA M Pos N J En Idx) as (k&(K&_&E&X&R&U)&_).
 destruct (issued _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) (proj1 K) J E)
  as (t&m0&P&[i [Z W]]&(d0&p0&y0&_&_&_&Own&_)&A&Y&_).
 pose proof (proj1 (proj1 Z)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) n m0) by exact (conj A (eq_trans (eq_sym Y) X)).
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [B C].
 assert (A1:WbRobNonzero.allocated_lane s j n t m0).
 { split;[|exact V]. split;[lia|]. split;[exact B|].
   specialize (R t i Z). rewrite X,Nat2Z.id in R.
   intros q U0. destruct (Nat.lt_ge_cases q k);[apply R|apply U];lia. }
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L A0 A1) as [-> ->].
 exact (NpcDeepLdIqInt.excludes _ _ _ _ H (proj1 A) Own (or_introl T0)).
Qed.
End PipelineLoadPfExclusive.
