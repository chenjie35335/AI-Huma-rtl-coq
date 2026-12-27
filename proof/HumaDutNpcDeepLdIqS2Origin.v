From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutTrace HumaDutPipelineWriteCache HumaDutPipelineWriteFeedback
 HumaDutPipelineWriteHistory HumaDutPipelineWriteAgain.
Import HumaNative.
From Huma Require Import HumaDutNpcDeepLdIqS2Grant HumaDutNpcDeepLdIqS2Switch.
Module NpcDeepLdIqS2Origin.
Import PipelineWriteCache PipelineWriteFeedback PipelineWriteHistory NpcDeepLdIqS2Switch.
Lemma classify d st i q:observed d st -> (14<=i<18)%nat -> response st q i ->
 (flag st (id (live i))=true /\ packet (word st (id (reply i))) q) \/
 (i=17%nat /\ flag st 177355=true /\ NpcDeepLdIqS2Switch.saved st q).
Proof.
 intros H I V. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];try (left;exact V).
 destruct (fourth _ _ _ H V) as [X|X];[now left|right;exact (conj eq_refl X)].
Qed.
Theorem source init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 response (fst(s(S j))) q i ->
 (flag (fst(s(S j))) (id (hit i))=true /\ current (fst(s(S j))) i q) \/
 ((0<j)%nat /\ i=17%nat /\ flag (fst(s(S j))) 177355=true /\ flag (fst(s j)) 177400=true /\
  launch (fst(s j)) (fst(s(S j))) i q).
Proof.
 intros L I V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (classify _ _ _ _ H I V) as [[A B]|[-> [A B]]].
 - left. destruct (selected _ _ _ H I (empty _ _ _ _ L) A) as [F Y].
   split;[exact F|]. split;[exact (PipelineWriteAgain.active _ _ _ H I F)|]. now rewrite <-Y.
 - right. destruct (NpcDeepLdIqS2Grant.recovered _ _ _ _ _ L B) as [J Z].
   exact (conj J (conj eq_refl (conj A Z))).
Qed.
Theorem origin init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 response (fst(s(S j))) q i -> exists k,trail s i q k (S j).
Proof.
 intros L I V. destruct (source _ _ _ _ _ _ L I V) as [[_ C]|(J&_&_&_&T)].
 - exact (back _ _ _ _ _ _ L I ltac:(lia) (or_introl C)).
 - exists (S j). split;[lia|]. split;[exact T|intros;lia].
Qed.
End NpcDeepLdIqS2Origin.
