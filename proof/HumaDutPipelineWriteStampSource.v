From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutLdOwnerRead HumaDutPipelineWriteFault
 HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Capture.
Import NpcDeepLdIqS2Address NpcDeepLdIqS2Capture.

From Huma Require Import HumaDutPipelineWriteStamp HumaDutPipelineWriteStampTrail HumaDutPipelineWritePower HumaDutPipelineWriteContest.
From Huma Require Import HumaDutPipelineRetryEntry HumaDutPipelineRetryCause HumaDutWbRobRetained HumaDutPipelineWriteCache.
Module PipelineWriteStampSource.
Import PipelineWriteHistory PipelineWriteStamp PipelineWriteStampTrail PipelineWriteContest.
Definition history (s:nat->IFF) i q a e k j:=
 (1<k<=j)%nat /\ launch (fst(s (Nat.pred k))) (fst(s k)) i q /\ physical (fst(s k)) i=a /\
 word (fst(s k)) (LdOwnerRead.ff q 3)=e /\ flag (fst(s(Nat.pred k))) (id (gate (row i)))=true /\
 (forall t,(k<=t<j)%nat -> old (fst(s t)) i q a e).
Lemma back_issue init env s j i q a e h:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 ((live (fst(s j)) i q a e /\ ((j<h)%nat -> PipelineRetryEntry.issue (fst(s j)) i=true)) \/ held (fst(s j)) i q a e) -> exists k,((k<h)%nat -> PipelineRetryEntry.issue (fst(s k)) i=true) /\ history s i q a e k j.
Proof.
 induction j as [|j IH];[lia|].
 intros L I T C.
 assert (P: (0<j)%nat /\ ((launch (fst(s j)) (fst(s(S j))) i q /\ physical (fst(s(S j))) i=a /\
  word (fst(s(S j))) (LdOwnerRead.ff q 3)=e /\ flag (fst(s j)) (id (gate (row i)))=true /\ ((S j<h)%nat -> PipelineRetryEntry.issue (fst(s(S j))) i=true)) \/ old (fst(s j)) i q a e)).
 { destruct C as [[X F]|Y].
   - destruct (active_prior _ _ _ _ _ _ _ _ L I X) as [A [[P [Z [M V]]]|B]];[split;[exact A|left;auto]|auto].
   - destruct (PipelineWriteStampTrail.saved_prior _ _ _ _ _ _ _ _ L I Y) as [A B]. exact (conj A (or_intror B)). }
 destruct P as [J [[A [V [W [R F]]]]|B]].
 - exists (S j). split;[exact F|]. split;[lia|]. split;[exact A|]. split;[exact V|]. split;[exact W|]. split;[exact R|intros;lia].
 - assert (K:(live (fst(s j)) i q a e /\ ((j<h)%nat -> PipelineRetryEntry.issue (fst(s j)) i=true)) \/ held (fst(s j)) i q a e) by (destruct B as [A|[[_ F] A]];auto).
   destruct (IH (DutEdge.previous _ _ _ _ L) I J K) as (k&F&N&Q&V&Z&G&W).
   exists k. split;[exact F|]. split;[lia|]. split;[exact Q|]. split;[exact V|]. split;[exact Z|]. split;[exact G|].
   intros t A. destruct (Nat.eq_dec t j) as [->|E];[exact B|apply W;lia].
Qed.
Lemma back init env s j i q a e:
 DutTrace.legal init env s j -> (14<=i<18)%nat -> (0<j)%nat ->
 live (fst(s j)) i q a e \/ held (fst(s j)) i q a e -> exists k,history s i q a e k j.
Proof.
 intros L I J C.
 assert (G: (live (fst(s j)) i q a e /\ ((j<0)%nat -> PipelineRetryEntry.issue (fst(s j)) i=true)) \/
            held (fst(s j)) i q a e).
 { destruct C as [A|B]; [left; split; [exact A|intros;lia]|right;exact B]. }
 destruct (back_issue init env s j i q a e 0%nat L I J G) as (k&_&H). exists k. exact H.
Qed.

Definition source env (s:nat->IFF) q j i k:=trail s i q k (S j) /\ claimed env s i q k /\
 flag (fst(s(Nat.pred k))) (id (gate (row i)))=true /\
 request (fst(s j)) i=physical (fst(s k)) i /\
 word (fst(s k)) (LdOwnerRead.ff q 3)=word (fst(s(S j))) (LdOwnerRead.ff q 3).
Definition tracked (s:nat->IFF) q j i k:=((k<S j)%nat -> PipelineRetryEntry.issue (fst(s k)) i=true) /\ forall t,(k<=t<S j)%nat ->
 old (fst(s t)) i q (physical (fst(s k)) i) (word (fst(s k)) (LdOwnerRead.ff q 3)).
Lemma tracking init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineWriteFault.current (fst(s(S j))) q i=true ->
 exists k,source env s q j i k /\ tracked s q j i k.
Proof.
 intros L I R E. unfold PipelineWriteFault.current in E. apply Z.eqb_eq in E.
 destruct (PipelineWritePort.previous _ _ _ _ _ _ L I R) as [A P].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (conj (conj (PipelineWriteAgain.active _ _ _ H I A) P)
   (conj (proj1 (requested _ _ _ _ _ _ L I P)) (eq_trans (stamp _ _ _ _ _ _ L I R) E))) as X.
 destruct (back_issue _ _ _ _ _ _ _ _ (S j) L I ltac:(lia) (or_introl (conj X (fun U:(S j<S j)%nat=>False_rect _ (Nat.lt_irrefl (S j) U))))) as (k&O&T&U&V&Z&G&W).
 assert (Y:trail s i q k (S j)).
 { split;[exact T|]. split;[exact U|].
   intros t J. destruct (W _ J) as [[D _]|[B [D _]]];[left;exact D|right;exact (conj (proj1 B) D)]. }
 exists k. split;[|unfold tracked;rewrite V,Z;exact (conj O W)]. split;[exact Y|]. split.
 - destruct k as [|k];[lia|]. split;[lia|]. exact (conj (PipelineWritePower.powered _ _ _ _ _ _ _ L I R Y) U).
 - exact (conj G (conj (eq_sym V) Z)).
Qed.
Lemma origin init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineWriteFault.current (fst(s(S j))) q i=true ->
 exists k,source env s q j i k.
Proof.
 intros L I R E. destruct (tracking _ _ _ _ _ _ L I R E) as (k&Y&_). now exists k.
Qed.
Lemma absent init env s q j i k :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> tracked s q j i k -> (k<S j)%nat ->
 flag (fst(s k)) (id (PipelineWriteCache.hit i))=false.
Proof.
 intros L I [A _] T. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 destruct (flag _ _) eqn:F;[|reflexivity].
 pose proof (proj1 (proj2 (PipelineRetryCause.response _ _ H i I F))) as D. rewrite (A T) in D. discriminate.
Qed.
End PipelineWriteStampSource.
