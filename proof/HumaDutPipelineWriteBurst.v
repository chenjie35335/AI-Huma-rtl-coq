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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.

From Huma Require Import HumaDutPipelineRetryKept.

From Huma Require Import HumaDutPipelineWriteRun.
From Huma Require Import HumaDutPipelineWriteBacklog HumaDutPipelineWriteStart.
Import PipelineWriteRun PipelineWriteBacklog PipelineWriteStart.
From Huma Require Import HumaDutPipelineWriteHorizon HumaDutPipelineWriteBlocks
 HumaDutPipelineWriteRoute HumaDutPipelineWriteLatency.
Import PipelineWriteRoute PipelineWriteBlocks.

From Huma Require Import HumaDutPipelineWriteQuota.
Module PipelineWriteBurst.
Import PipelineWriteQuota.
Definition queue s u a i:=forall j,(u<j<a+5)%nat -> slot s u j i.
Lemma gather init env s h q i k p u a:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> (14<=i<18 /\ k<=u /\ a+5<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> flag (fst(s u)) 89879=true ->
 first s u a -> queue s u a i.
Proof.
 intros L N T [B [_ [_ X]]] G D j J. pose proof (proj1 B) as Z.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as K.
 pose proof (proj2 (X (S u) ltac:(lia))) as P.
 refine (each _ _ _ u _ i K ltac:(lia) _
   (PipelineRetryKept.kept _ _ _ _ i q K ltac:(lia) ltac:(lia) (proj1 (X (S j) ltac:(lia))))).
 intros c l C I V. exact (PipelineWriteHorizon.quiet _ _ _ _ u a L N G P D c l
  ltac:(lia) I (proj2 (X (S c) ltac:(lia))) V).
Qed.
Definition stretch s u a i:=forall j n,
 (u+(i-14)*n<=j /\ j+n<=a+4)%nat ->
 (exists b,(u<b /\ b+n<=j+n+1)%nat /\ delayed s b n) \/
 (i=17%nat /\ exists b,(j<=b<=j+n)%nat /\ traffic s b).
Lemma range_ init env s h u a i:DutTrace.legal init env s h ->
 (14<=i<18 /\ u<=a /\ a+5<=h)%nat -> queue s u a i -> stretch s u a i.
Proof.
 intros L T W j n J. pose proof (Nat.le_0_l ((i-14)*n)) as P.
 destruct (n<=?tally s (S j) n)%nat eqn:H.
 { apply Nat.leb_le in H. left. exists (S j). split;[lia|].
   exact (consequence _ _ _ _ (S j) n L ltac:(lia) (full s (S j) n H)). }
 apply Nat.leb_gt in H.
 assert (E:exists b,(j<b<=j+n)%nat /\ high (fst(s b))=false).
 { destruct (existsb (fun b=>negb (high (fst(s b)))) (seq (S j) n)) eqn:R.
   - apply existsb_exists in R as (b&I&Y). apply in_seq in I. exists b;split;[lia|exact (proj1 (negb_true_iff _) Y)].
   - assert (U:(n<=tally s (S j) n)%nat).
     { unfold tally. rewrite <- (seq_length n (S j)) at 1. apply NoDup_incl_length;[apply seq_NoDup|].
       intros b B. apply filter_In. split;[exact B|].
       destruct (high (fst(s b))) eqn:M;[reflexivity|].
       assert (C:existsb (fun b=>negb (high (fst(s b)))) (seq (S j) n)=true)
         by (apply existsb_exists;exists b;split;[exact B|rewrite M;reflexivity]). congruence. }
     lia. }
 destruct E as (b&B&Y). destruct (W b ltac:(lia)) as [(l&O&_&C&D&_)|[[I R]|[_ R]]].
 - unfold high in Y. rewrite C,D in Y. discriminate.
 - right. split;[exact I|]. destruct R as [R|R];[exists b|exists (Nat.pred b)];split;auto;lia.
 - destruct (R n ltac:(lia)) as (r&Z&F). left;exists r;split;[lia|exact F].
Qed.

Definition paced s u a i:=PipelineWriteLatency.pressure s u a i /\ queue s u a i /\ stretch s u a i /\
 (forall j,(u+4<=j<a+5)%nat -> tally s (S u) (j-u)=0%nat ->
   i=17%nat /\ (traffic s j \/ traffic s (Nat.pred j))) /\
 (forall j,(u<=j<a+4)%nat -> traffic s j -> traffic s (S j) ->
   (probe (fst(s j)) /\ walker (fst(s(S j)))) \/ (walker (fst(s j)) /\ probe (fst(s(S j))))).
Lemma complete init env s h q i k p u a:DutTrace.legal init env s h ->
 StqFastTypeQPlain.no_atomic s h -> (14<=i<18 /\ k<=u /\ a+5<p<=h)%nat ->
 PipelineWriteSpell.blocked env s i q k p -> flag (fst(s u)) 89879=true ->
 first s u a -> paced s u a i.
Proof.
 intros L N T B G D. pose proof (proj1 D) as A.
 pose proof (gather _ _ _ _ _ _ _ _ _ _ L N T B G D) as W.
 pose proof (proj2 (proj2 (proj2 B))) as X.
 split.
 - pose proof (PipelineWriteHorizon.bound _ _ _ _ u a L N G (proj2 (X (S u) ltac:(lia))) D i q k p T B) as U.
   pose proof (charge s u a i ltac:(lia) U) as E.
   split;[exact E|]. intros n M.
   destruct (streak s (S u) (a+4-u)%nat (expense s u a i) n (conj M E)) as (j&Y&V).
   exists j. split;[lia|]. exact (consequence _ _ _ _ j n L ltac:(lia) V).
 - split;[exact W|]. split;[exact (range_ _ _ _ _ u a i L ltac:(lia) W)|]. split.
   + intros j J Y. replace (j-u)%nat with ((j-u-1)+1)%nat in Y by lia.
     rewrite divide in Y. replace (S u+(j-u-1))%nat with j in Y by lia.
     destruct (W j ltac:(lia)) as [(l&Z&_&C&R&_)|[M|[M _]]];[|exact M|lia].
     assert (tally s j 1=1%nat) by (unfold tally;cbn [seq filter];unfold high;rewrite C,R;reflexivity).
     lia.
   + intros j J [V _] [Y _]. exact (opposite _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
       (proj2 (X (S j) ltac:(lia))) V Y).
Qed.
End PipelineWriteBurst.
