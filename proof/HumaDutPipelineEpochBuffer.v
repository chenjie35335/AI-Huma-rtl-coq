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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutLdOwnerRead HumaDutNpcDeepLdIqS2Address.
Import NpcDeepLdIqS2Address.

From Huma Require Import HumaDutPipelineWriteStamp HumaDutPipelineWritePower.
From Huma Require Import HumaDutPipelineWriteRsMux HumaDutPipelineWriteCache
 HumaDutPipelineWriteStampSource HumaDutPipelineWriteInput HumaDutPipelineWriteHold
 HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutNpcDeepLdIqS2Grant.

Import HumaNative.

From Huma Require Import HumaDutPipelineEpochReply.
Import PipelineEpochReply.
Module PipelineEpochBuffer.
Import PipelineWriteCache PipelineWriteHistory PipelineWriteStamp PipelineWriteStampSource.

Lemma prior init env s j i q :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteRsMux.response (fst(s(S j))) q i ->
 (exists k,normal env s q i k (S j) /\ tracked s q j i k) \/
 (i=17%nat /\ flag (fst(s(S j))) 177355=true /\ flag (fst(s j)) 177400=true /\
  launch (fst(s j)) (fst(s(S j))) i q).
Proof.
 intros L I (A&B&C&D). destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (route _ _ q i H I (conj A (conj B C))) as [[V W]|[E [J Z]]].
 2: { subst i. right. exact (conj eq_refl (conj J (proj2 (NpcDeepLdIqS2Grant.recovered _ _ _ _ _ L Z)))). }
 left. destruct (PipelineWriteCache.selected _ _ _ H I (PipelineWriteCache.empty _ _ _ _ L) V) as [F Y].
 assert (P:packet (word (fst(s(S j))) (id (slot i))) q) by (rewrite <-Y,<-W;exact (conj B C)).
 assert (X:actual (fst(s(S j))) i=word (fst(s(S j))) (LdOwnerRead.ff q 3))
   by (unfold actual;rewrite <-Y,<-W;exact D).
 pose proof (PipelineWriteAgain.active _ _ _ H I F) as Act.
 destruct (back_issue _ _ _ _ _ _ (queued (fst(s(S j))) i) _ (S j) L I ltac:(lia)
   (or_introl (conj (conj (conj Act P) (conj eq_refl X)) (fun Y:(S j<S j)%nat=>False_rect _ (Nat.lt_irrefl _ Y))))) as (k&O&T&U&Phys&Z&G&R).
 assert (Tr:trail s i q k (S j)).
 { split;[exact T|]. split;[exact U|].
   intros t J. destruct (R _ J) as [[D0 _]|[[B0 _] [D0 _]]];[left;exact D0|right;exact (conj B0 D0)]. }
 assert (Pw:forall t,(k<=S t<=S j)%nat -> MatchDecodeBus.powered (env t)=true).
 { intros t T0. destruct (Nat.eq_dec t j) as [->|M].
   - exact (PipelineWritePower.slot _ _ _ _ _ L I Act).
   - pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as J.
     destruct (proj2 (proj2 Tr) (S t) ltac:(lia)) as [[B0 _]|[_ [B0 _]]].
     + exact (proj1 (proj2 (PipelineWriteInput.queued _ _ _ _ _ _ J I
         (proj1 (PipelineWriteHold.verify i I)) B0))).
     + exact (PipelineWritePower.slot _ _ _ _ _ J I B0). }
 exists k. split;[|unfold tracked;rewrite Phys,Z;exact (conj O R)]. split;[exact F|]. split;[exact Tr|]. split.
 - exact (conj (proj1 T) (conj (Pw (Nat.pred k) ltac:(lia)) U)).
 - exact (conj G (conj Z Pw)).
Qed.
End PipelineEpochBuffer.
