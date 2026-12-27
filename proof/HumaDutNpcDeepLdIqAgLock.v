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

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.

From Huma Require Import HumaDutStqFastTypeQBFwdRoute.

From Huma Require Import HumaDutStqFastGate.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutPipelineJoint.
From Huma Require Import HumaDutNpcDeepLdIqAgPressure HumaDutNpcDeepLdIqBruRelay
 HumaDutNpcDeepLdIqStdPressure HumaDutNpcDeepLdIqStaPressure HumaDutStqFastTypeQBWakeCover.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrComplete.
Module NpcDeepLdIqAgLock.
Import StqFastTypeQBFwdRoute StqFastGate StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime
 WbRobRetained NpcDeepLdIqAgPressure.
Definition hold (s:nat->IFF) k a :=
 forall i,(i=18 \/ i=20 \/ i=22 \/ i=25)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i -> StqFastTypeQBHeldLocked.carried (fst(s(S k))) i.
Lemma full init env s t k a :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> (0<k<=t)%nat ->
 hold s k a -> forall i,(16<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i -> StqFastTypeQBHeldLocked.carried (fst(s(S k))) i.
Proof.
 intros L N T D i I H P.
 destruct (Nat.eq_dec i 24) as [->|X].
 { exfalso. apply P. exact (StqFastTypeQBWakeCsrComplete.priority _ _ _ k a
     (prefix _ _ _ _ k L (proj2 T)) (PipelineJoint.plain s t k N (proj2 T)) (proj1 T) H). }
 destruct (in_dec Nat.eq_dec i [16;17;19;21;23;26]%nat) as [B|B].
 - cbn in B. repeat destruct B as [<-|B];try (exfalso;apply P;exact Logic.I). contradiction.
 - cbn in B. exact (D i ltac:(lia) H P).
Qed.
Lemma hit st a : hit_port st a -> fast st a=true.
Proof.
 intros (i&I&X). apply existsb_exists. exists (feed i).
 split;[apply nth_In;change (i<27)%nat;lia|exact X].
Qed.
Theorem masked init env s t k a :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> (0<k<t)%nat ->
 a<>0 -> ready env s k t -> locked s k a t ->
 (forall i,(12<=i<16)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=false) ->
 StqFastTypeQBHeldWideTime.pressure s k a t.
Proof.
 intros L N T NZ R U H i I G V.
 destruct (le_dec 16 i) as [A|A];[exact (U i ltac:(lia) G V)|].
 exfalso. destruct (le_dec 12 i) as [B|B].
 { rewrite (H i ltac:(lia)) in G;discriminate. }
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as K.
 pose proof (PipelineJoint.plain s t k N ltac:(lia)) as P.
 destruct k as [|k];[lia|].
 destruct (lt_dec i 6);[rewrite (NpcDeepLdIqBruRelay.excluded _ _ _ _ a i K ltac:(lia)) in G;discriminate|].
 destruct (lt_dec i 9);[rewrite (NpcDeepLdIqStdPressure.excluded _ _ _ _ a i K ltac:(lia)) in G;discriminate|].
 rewrite (NpcDeepLdIqStaPressure.excluded _ _ _ _ a i K P ltac:(lia)) in G. discriminate.
Qed.
Theorem pressure init env s t k a :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> (0<k<t)%nat ->
 a<>0 -> ready env s k t -> locked s k a t ->
 (fast (fst(s k)) a=true -> hit_port (fst(s k)) a) ->
 StqFastTypeQBHeldWideTime.pressure s k a t.
Proof.
 intros L N T NZ R U H.
 apply (masked _ _ _ _ _ _ L N T NZ R U).
 intros i I. apply not_true_iff_false. intro G.
 assert (F:fast (fst(s k)) a=true).
 { apply existsb_exists. exists (feed i). split;[apply nth_In;change (i<27)%nat;lia|exact G]. }
 rewrite (disjoint _ _ _ _ _ _ L N (proj2 T) NZ R U (H F) i I) in G. discriminate.
Qed.
Theorem retained init env s t j a :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t -> (S(S j)<t)%nat ->
 a<>0 -> ready env s (S j) t -> hold s (S j) a -> hit_port (fst(s(S j))) a ->
 StqFastTypeQBWakeCover.retained s j a.
Proof.
 intros L N T NZ R U H i I G V.
 assert (K:locked s (S j) a t).
 { intros p P X Y. split;[exact T|exact (full init env s t (S j) a L N ltac:(lia) U p P X Y)]. }
 exact (proj2 (pressure _ _ _ t (S j) a L N ltac:(lia) NZ R K (fun _=>H) i I G V)).
Qed.
End NpcDeepLdIqAgLock.
