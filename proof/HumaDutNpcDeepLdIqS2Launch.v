From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutTrace HumaDutEdge HumaDutPipelineWriteDcl
 HumaDutPipelineWriteFeedback HumaDutPipelineWriteHistory HumaDutPipelineWriteAgain.
Import HumaNative.

Import PipelineWriteFeedback.

From Huma Require Import HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Capture.

From Huma Require Import HumaDutNpcDeepLdIqS2Trail HumaDutNpcDeepLdIqS2Priority.
Module NpcDeepLdIqS2Launch.
Import NpcDeepLdIqS2Address NpcDeepLdIqS2Capture PipelineWriteHistory NpcDeepLdIqS2Trail.
Definition history (s:nat->IFF) i q a k j:=
 (1<k<=j)%nat /\ launch (fst(s (Nat.pred k))) (fst(s k)) i q /\ physical (fst(s k)) i=a /\
 (forall t,(k<=t<j)%nat -> old (fst(s t)) i q a).
Lemma back init env s j i q a:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 live (fst(s j)) i q a \/ held (fst(s j)) i q a -> exists k,history s i q a k j.
Proof.
 induction j as [|j IH];[lia|].
 intros L I T C.
 assert (P: (0<j)%nat /\ ((launch (fst(s j)) (fst(s(S j))) i q /\ physical (fst(s(S j))) i=a) \/ old (fst(s j)) i q a)).
 { destruct C as [X|Y].
   - exact (active_prior _ _ _ _ _ _ _ L I X).
   - destruct (NpcDeepLdIqS2Trail.saved_prior _ _ _ _ _ _ _ L I Y) as [A B]. exact (conj A (or_intror B)). }
 destruct P as [J [[A V]|B]].
 - exists (S j). split;[lia|]. split;[exact A|]. split;[exact V|intros;lia].
 - assert (K:live (fst(s j)) i q a \/ held (fst(s j)) i q a) by (destruct B as [A|[_ A]];auto).
   destruct (IH (DutEdge.previous _ _ _ _ L) I J K) as (k&N&Q&V&W).
   exists k. split;[lia|]. split;[exact Q|]. split;[exact V|].
   intros t Z. destruct (Nat.eq_dec t j) as [->|E];[exact B|apply W;lia].
Qed.
Lemma route init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> PipelineWriteDcl.returned (fst(s(S j))) q i ->
 exists k,history s i q (request (fst(s j)) i) k (S j).
Proof.
 intros L I R. apply (back _ _ _ _ _ _ _ L I ltac:(lia)). left.
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I R) as [A P].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (conj (conj (PipelineWriteAgain.active _ _ _ H I A) P) (proj1 (requested _ _ _ _ _ _ L I P))).
Qed.
Theorem origin init env s j i q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> PipelineWriteDcl.returned (fst(s(S j))) q i ->
 exists k,trail s i q k (S j) /\ request (fst(s j)) i=physical (fst(s k)) i.
Proof.
 intros L I R. destruct (route _ _ _ _ _ _ L I R) as (k&T&U&V&W).
 exists k. split;[|exact (eq_sym V)]. split;[exact T|]. split;[exact U|].
 intros t J. destruct (W _ J) as [[P _]|[B [P _]]];[left;exact P|right;exact (conj B P)].
Qed.
Theorem separate init env s j i l q q':DutTrace.legal init env s (S j) ->
 (14<=i<18)%nat -> (14<=l<18)%nat -> i<>l ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineWriteDcl.returned (fst(s(S j))) q' l ->
 exists k r,trail s i q k (S j) /\ trail s l q' r (S j) /\
 bitSlice (physical (fst(s k)) i) 6 10<>bitSlice (physical (fst(s r)) l) 6 10.
Proof.
 intros L I U E R S0. destruct (origin _ _ _ _ _ _ L I R) as (k&A&B).
 destruct (origin _ _ _ _ _ _ L U S0) as (r&C&D).
 exists k,r. split;[exact A|]. split;[exact C|].
 pose proof (NpcDeepLdIqS2Priority.separate _ _ _ _ _ _ _ _ L I U E R S0) as X.
 now rewrite (bank _ _ I),(bank _ _ U),B,D in X.
Qed.
End NpcDeepLdIqS2Launch.
