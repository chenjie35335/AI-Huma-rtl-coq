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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutRobDoneRecovery HumaDutStqFastTypeQBBirth
 HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBGrantAt.

From Huma Require Import HumaDutStqFastTypeQBYounger HumaDutStqFastTypeQRing HumaDutRobDoneCapacity
 HumaDutRobDoneOccupancy HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepTagOrder.
Module NpcDeepTagMarked.
Import StqFastTypeQRing StqFastTypeQBBirth WbRobRetained.
Lemma source init env s q t n m :
 DutTrace.legal init env s q -> RobHistory.redirects env s q -> (t<q)%nat ->
 WbRobEnqueue.targets (fst(s t)) n m -> unallocated s (S t) q n ->
 RobRecover.resident (fst(s q)) n -> branch env s q n t m.
Proof.
 intros L D T V U R.
 destruct (RobHistory.resident_source _ _ _ _ _ L ltac:(lia) D R) as (a&C&F&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H (proj1 R) V)) as G.
 destruct (Nat.lt_trichotomy a t) as [E|[->|E]];[|exact (conj C V)|].
 - rewrite (proj2 (proj2 C) t ltac:(lia)) in G. discriminate.
 - rewrite (U a ltac:(pose proof (proj1 C);lia)) in F. discriminate.
Qed.
Theorem marked init env s q t n m :
 DutTrace.legal init env s (S q) -> RobHistory.redirects env s (S q) ->
 StqFastTypeQBGrantAt.issue env s q ->
 DutTrace.signal (env q) reset_n_id 1 1 ->
 (0<t<q)%nat -> WbRobEnqueue.targets (fst(s t)) n m -> unallocated s (S t) q n ->
 let st:=fst(s q) in flag st 57664=true ->
 forall x,NpcDeepMaskBase.younger st n x ->
 StqFastTypeQBTrace.tagged s q (label st) t m.
Proof.
 intros L D G R T V U st F x [X [A Y]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (M:flag st 236994=true).
 { destruct (flag st 236994) eqn:E;[reflexivity|]. rewrite (RobOccupancy.ordinary d st H E) in F. discriminate. }
 pose proof (D q ltac:(lia) R (StqFastTypeQRRepair.repair d st H M (excludes _ _ H M))) as I.
 destruct (origin _ _ _ _ L R D M) as (a&b&C).
 assert (B:RobRecover.resident st n).
 { split;[pose proof (StqFastTypeQRing.length st x);lia|exists x;auto]. }
 pose proof (source _ _ _ _ _ _ _ P ltac:(intros r J;apply D;lia) (proj2 T) V U B) as S0.
 apply (StqFastTypeQBYounger.marked init env s q a b t m P G M C T (proj1 V)).
 apply (NpcDeepTagOrder.ordered _ _ _ _ _ _ _ _ _ _ P C S0).
 fold st. rewrite (proj1 (proj2 (physical d st H I))).
 assert (Z:idx st x=n) by (unfold idx;rewrite A;lia).
 assert (Q:RobCapacity.valid st) by (destruct q;[lia|exact (proj1 (RobCapacity.on_trace _ _ _ _ P))]).
 rewrite <-Z,relative by (unfold RobCapacity.valid in Q;lia). exact Y.
Qed.
End NpcDeepTagMarked.
