From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutStqFastTypeQBHeldTime.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobNonzero HumaDutStqFastTypeQPlain HumaDutPipelineJoint.

From Huma Require Import HumaDutNpcDeepLdIqAgPressure HumaDutWbRobEdge.

From Huma Require Import HumaDutNpcDeepLdIqAluResident HumaDutPipelineCoverage
 HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldSeedMem
 HumaDutNpcDeepLdIqMemory HumaDutWbRobEnqueue HumaDutWbRobNonzero HumaDutWbRobOwner HumaDutFrame.
Module NpcDeepLdIqAluPast.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldOneIssue.
Lemma memory init env s j p m k u v z :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (p<j)%nat -> (m<128)%nat -> DutTrace.signal (env p) reset_n_id 1 1 ->
 emission s j m k u -> unallocated s p j m -> mem_result (fst(s p)) m v z -> False.
Proof.
 intros L N P M R [K [U [E [X [Fr Un]]]]] W D.
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ k u (prefix _ _ _ _ k L ltac:(lia)) (proj1 K) U E)
   as (t&b&[i [A _]]&F&Y&G&_).
 pose proof (proj1 (proj1 A)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (V:WbRobEnqueue.targets (fst(s(S t))) m b) by exact (conj Y (eq_trans (eq_sym G) X)).
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H M V)) as Alloc.
 specialize (Fr t i A). rewrite X,Nat2Z.id in Fr.
 assert (J:WbRobNonzero.allocated_lane s p m t b).
 { split;[|exact V]. split.
   - destruct (Nat.lt_ge_cases (S t) p);[lia|].
     unfold WbRobOwner.allocated in Alloc. rewrite (W (S t) ltac:(lia)) in Alloc. discriminate.
   - split;[exact Alloc|]. intros a B;destruct (Nat.lt_ge_cases a k);[apply Fr|apply Un];lia. }
 apply (NpcDeepLdIqMemory.excluded _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia))
   J F M (PipelineJoint.plain s j p N ltac:(lia)) R).
 exact (StqFastTypeQBHeldSeedMem.trace _ _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) D).
Qed.
Theorem excludes init env s t p j v n z :
 DutTrace.legal init env s t -> covers env s t -> (0<p<j /\ j<t)%nat -> v<>0 ->
 ready env s p t -> quiet s (S p) t v -> StateNextProducer.issued (fst(s p)) n v z ->
 forall u,(u<6)%nat -> ~NpcDeepLdIqAluResident.hit (fst(s j)) v u.
Proof.
 intros L C T NZ R Q D u U G.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as J.
 pose proof (PipelineJoint.plain s t j (proj1 C) ltac:(lia)) as N.
 destruct (NpcDeepLdIqAluResident.owner _ _ _ _ u v J (proj2 (PipelineCoverage.combined _ _ _ _ J N))
   ltac:(lia) U G (proj1 (R j ltac:(lia))) NZ) as (m&k&E&Y&A).
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p n v z L C ltac:(lia) NZ
    (CsrPathIqLoadMatch.memory _ _ _ _ p v L (proj1 C) ltac:(lia) NZ) D) as V.
 destruct (StqFastTypeQBHeldSeedOwner.pair _ _ _ _ (S p) p j m n v L C ltac:(lia)
    (proj1 (R p ltac:(lia))) ltac:(intros r W;apply R;lia) Q V Y) as [-> W].
 rewrite Nat.min_l,Nat.max_r in W by lia.
 pose proof (proj1 (proj1 (proj1 Y))) as M.
 destruct D as [D|D].
 - pose proof (StqFastTypeQBHeldOnceEdge.cleared _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) D (W p ltac:(lia))) as B.
   pose proof (preserve _ _ _ (S p) j m J ltac:(lia) M ltac:(intros a H;apply W;lia) B j ltac:(lia)) as Z0.
   unfold WbRobEdge.ready in Z0. congruence.
 - exact (memory init env s j p m k u v z J N ltac:(lia) M (proj1 (R p ltac:(lia))) E W D).
Qed.
Theorem locked init env s t p j v n z :
 DutTrace.legal init env s t -> covers env s t -> (0<p<j /\ j<t)%nat -> v<>0 ->
 ready env s p t -> quiet s (S p) t v -> StateNextProducer.issued (fst(s p)) n v z ->
 NpcDeepLdIqAgPressure.locked s j v t.
Proof.
 intros L C T NZ R Q D i I H V. exfalso.
 pose proof (excludes init env s t p j v n z L C T NZ R Q D) as E.
 assert (A:i=16%nat \/ i=17%nat \/ i=18%nat \/ i=19%nat \/ i=20%nat \/ i=21%nat \/ i=22%nat \/
          i=23%nat \/ i=24%nat \/ i=25%nat \/ i=26%nat) by lia.
 repeat destruct A as [->|A];try (apply V;exact Logic.I).
 - exact (E 3%nat ltac:(lia) (or_introl H)).
 - exact (E 2%nat ltac:(lia) (or_introl H)).
 - exact (E 1%nat ltac:(lia) (or_introl H)).
 - exact (E O ltac:(lia) (or_intror (conj eq_refl H))).
 - exact (E 0%nat ltac:(lia) (or_introl H)).
 - subst i. exact (V Logic.I).
Qed.
End NpcDeepLdIqAluPast.
