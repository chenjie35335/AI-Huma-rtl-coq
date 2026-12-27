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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineRetryKept.

From Huma Require Import HumaDutPipelineWriteEight.

From Huma Require Import HumaDutPipelineWriteBlackout HumaDutPipelineRetryWho.

From Huma Require Import HumaDutPipelineWriteStep HumaDutPipelineWriteEight.
Module PipelineWriteVolume.
Definition blocked_fill (s:nat->IFF) j i:=exists l,(14<=l<=i)%nat /\
 PipelineRetryWho.hazard (fst(s j)) (fst(s(S j))) l.
Definition occupied (s:nat->IFF) j i:=blocked_fill s j i \/
 (i=17%nat /\ (flag (fst(s j)) 177400=true \/ flag (fst(s(Nat.pred j))) 177400=true)).
Definition cost s u i := exists xs,NoDup xs /\ (20<=i+List.length xs)%nat /\
 forall j,In j xs -> (u<j<u+7)%nat /\ occupied s j i.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Theorem bound i q k p u:(14<=i<18 /\ k<=u /\ u+7<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> flag (fst(s u)) 89879=true -> cost s u i.
Proof.
 intros T [B [_ [_ X]]] G. pose proof (proj1 B) as J.
 pose proof (WbRobRetained.prefix _ _ _ _ (u+7)%nat L ltac:(lia)) as K.
 assert (A:forall b,(u<=b<u+7)%nat -> MatchDecodeBus.powered (env b)=true).
 { intros b U. exact (proj2 (X (S b) ltac:(lia))). }
 assert (H:forall b,(u<b<u+7)%nat -> PipelineWriteStep.held s u b).
 { intros b U c l C I V.
   exact (PipelineWriteBlackout.isolated _ _ _ c u l (WbRobRetained.prefix _ _ _ _ (S c) K ltac:(lia))
     ltac:(intros a m Y;apply N;lia) ltac:(lia) I (A u ltac:(lia)) (A c ltac:(lia)) G V). }
 pose proof (PipelineRetryKept.kept _ _ _ _ i q K ltac:(lia) ltac:(lia) (proj1 (X (u+7)%nat ltac:(lia)))) as W.
 destruct (PipelineWriteStep.count _ _ _ u _ i K ltac:(lia) ltac:(lia) H W) as (xs&D&R&Y).
 exists xs. split;[exact D|]. split;[lia|].
 intros b V. destruct (Y b V) as (M&n&U&Z). split;[exact M|].
 destruct Z as [Z|[E Z]];[left;exists n;auto|right;split;[lia|exact Z]].
Qed.
Lemma required q i l p t u k:0<=q<64 -> (14<=i<18 /\ 14<=l<18 /\ k<=u<t /\ t<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> claimed env s l q p -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 flag (fst(s u)) 89879=true -> cost s u i.
Proof.
 intros Q T B C A G.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d H].
 assert (Y:NpcDeepLdFlush.killed (fst(s u)) q=true).
 { rewrite (proj1 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),G. reflexivity. }
 pose proof (PipelineWriteEight.duration _ _ _ _ q i l p t u k L N Q ltac:(lia) B C A Y).
 exact (bound i q k p u ltac:(lia) B G).
Qed.
End Trace.
Lemma continuous s u:cost s u 14 -> forall j,(u<j<u+7)%nat ->
 PipelineRetryWho.hazard (fst(s j)) (fst(s(S j))) 14.
Proof.
 intros (xs&D&T&V) j J.
 assert (I:incl xs (seq (S u) 6)) by (intros b B;apply in_seq;pose proof (proj1 (V b B));lia).
 assert (W:incl (seq (S u) 6) xs) by (apply NoDup_length_incl;[exact D|rewrite seq_length;lia|exact I]).
 destruct (proj2 (V j (W j ltac:(apply in_seq;lia)))) as [(l&U&E)|[U _]];[replace 14%nat with l by lia;exact E|lia].
Qed.
End PipelineWriteVolume.
