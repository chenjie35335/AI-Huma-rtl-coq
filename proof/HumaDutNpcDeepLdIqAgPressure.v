From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutStqDataMerge.
Import StqDataMerge.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldGrant HumaDutStqFastGate HumaDutWbRobCommit.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutLoadCore HumaDutNpcDeepLdIqAgConflict HumaDutNpcDeepLdIqAgNext
 HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutPipelineJoint.
Module NpcDeepLdIqAgPressure.
Import StqFastTypeQBFwdRoute StqFastGate StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime
 WbRobRetained.
Definition hit_port st a := exists i,(16<=i<27)%nat /\ StqDataMerge.hit st a (feed i)=true.
Definition locked (s:nat->IFF) k a t :=
 forall i,(16<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i -> (S k<t)%nat /\ StqFastTypeQBHeldLocked.carried (fst(s(S k))) i.
Lemma writer init env s j i a :
 DutTrace.legal init env s j -> DutTrace.signal (env j) reset_n_id 1 1 ->
 LoadLogic.flag (fst(s j)) 89879=false -> (i<27)%nat -> priority (fst(s j)) i ->
 StqDataMerge.hit (fst(s j)) a (feed i)=true ->
 exists n z, StateNextProducer.int_result (fst(s j)) n a z.
Proof.
 intros Q U Z N V H.
 destruct (Frame.at_edge _ _ _ _ Q) as [d D].
 destruct (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
   (WbRobCommit.running _ _ _ _ Q U) Z N V H) as (w&l&r&M1&C&D0).
 pose proof (proj1 (StqFastPath.packet _ _ _ _ _ _ _ D M1 C H)) as A.
 eexists _,_. exists w,l,r. exact (conj M1 (conj D0 (conj A (conj eq_refl eq_refl)))).
Qed.
Theorem disjoint init env s t k a :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> (k<t)%nat ->
 a<>0 -> ready env s k t -> locked s k a t -> hit_port (fst(s k)) a ->
 forall i,(12<=i<16)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=false.
Proof.
 intros L B T NZ R Lock (p&P&Hit) i I.
 destruct (R k ltac:(lia)) as [U Z].
 destruct (StqFastTypeQBHeldLocked.decide (fst(s k)) p) as [Y|D].
 - destruct (writer init env s k p a (prefix _ _ _ _ k L ltac:(lia)) U Z ltac:(lia) Y Hit) as (n&z&A).
   exact (NpcDeepLdIqAgConflict.excludes _ _ _ k i a n z (prefix _ _ _ _ (S k) L ltac:(lia))
     (PipelineJoint.plain s t (S k) B ltac:(lia)) NZ (or_introl A) I).
 - destruct (Lock p P Hit D) as [J C].
   pose proof (prefix _ _ _ _ (S(S k)) L ltac:(lia)) as L2.
   destruct (retry _ _ _ _ _ _ L2 (fun p Y=> R p ltac:(lia)) Hit D C) as [A [Q _]].
   destruct (R (S k) ltac:(lia)) as [V W].
   destruct (writer init env s (S k) p a (prefix _ _ _ _ (S k) L ltac:(lia)) V W ltac:(lia) A Q) as (n&z&X).
   exact (NpcDeepLdIqAgNext.delayed _ _ _ k i a n z L2 (PipelineJoint.plain s t (S(S k)) B ltac:(lia)) U NZ X I).
Qed.
End NpcDeepLdIqAgPressure.
