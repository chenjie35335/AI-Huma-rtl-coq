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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobOwner HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutExLoadReplay.

From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore.

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting HumaDutWbRobNonzero.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldBefore StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedPort HumaDutStqFastTypeQBHeldSeedMem HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLifeWait HumaDutExLoadReplay.
Module StqFastTypeQBHeldSeedExclusive.
Lemma unique init env s t p q n a z y :
 DutTrace.legal init env s t -> covers env s t -> (p<q<t)%nat ->
 unallocated s p q n -> int_result (fst(s p)) n a z -> int_result (fst(s q)) n a y -> False.
Proof.
 intros L C T U A B.
 pose proof (StateNextProducer.bound _ _ _ _ (or_introl A)) as N.
 destruct (StqFastTypeQBHeldSeedPort.result _ _ _ _ p _ _ _ L C ltac:(lia) A) as (k&u&E&K&En&Idx&_).
 destruct (StqFastTypeQBHeldSeedPort.result _ _ _ _ q _ _ _ L C ltac:(lia) B) as (l&v&F&J&_&_&Sg&_).
 assert (R:emission s q n k u).
 { destruct E as (D&G&H&I&M&Y). split;[lia|]. refine (conj G (conj H (conj I (conj M _)))).
   intros r P. destruct (Nat.lt_ge_cases r p);[apply Y|apply U];lia. }
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia)) N R F) as [<- <-].
 exact (Sg p ltac:(lia) En Idx E).
Qed.
Lemma memory init env s t p q n a z y :
 DutTrace.legal init env s t -> covers env s t -> (p<t /\ q<t)%nat ->
 unallocated s (Nat.min p q) (Nat.max p q) n ->
 int_result (fst(s p)) n a z -> mem_result (fst(s q)) n a y -> False.
Proof.
 intros L C T U A B.
 pose proof (StateNextProducer.bound _ _ _ _ (or_introl A)) as N.
 destruct (StqFastTypeQBHeldSeedPort.result _ _ _ _ p _ _ _ L C ltac:(lia) A) as (k&u&_&_&_&_&_&d&m&[[D [X Y]] H]&F).
 assert (W:WbRobNonzero.allocated_lane s q n d m).
 { split;[|exact H]. split;[|split;[exact X|intros r P;destruct (Nat.lt_ge_cases r p);[apply Y|apply U];lia]].
   destruct (Nat.le_gt_cases (S(S d)) q);[assumption|].
   unfold WbRobOwner.allocated in X. rewrite (U (S d) ltac:(lia)) in X. discriminate. }
 pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
 pose proof (DutEdge.previous _ _ _ _ Lq) as L0.
 assert (R:DutTrace.signal (env q) reset_n_id 1 1).
 { apply (NpcDeepLifeWait.power _ _ _ _ L0). apply (StqFastTypeQBHeldBefore.power _ _ _ _ L0).
   destruct B as (c&e&b&_&T0&_). unfold ExLoadReplay.hit in T0.
   repeat apply andb_prop in T0 as [T0 _]. exact T0. }
 apply (NpcDeepLdIqMemory.excluded _ _ _ _ _ _ _ Lq W F N ltac:(intros i l V;apply (proj1 C);lia) R).
 exact (StqFastTypeQBHeldSeedMem.trace _ _ _ _ _ _ _ L0 B).
Qed.
End StqFastTypeQBHeldSeedExclusive.
