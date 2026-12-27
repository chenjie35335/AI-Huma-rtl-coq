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
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteFeedback.
Import PipelineWriteFeedback.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutPipelineWriteTrigger
 HumaDutPipelineWriteDc HumaDutPipelineWriteEpoch HumaDutPipelineEpoch HumaDutPipelineDcw
 HumaDutNpcDeepLdIqRpTarget HumaDutNpcDeepLdIqRpUnique HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep.
Import PipelineWriteSpell.
Module PipelineWriteContest.
Definition claimed (env:nat->State) (s:nat->IFF) i q k:=(1<k)%nat /\ MatchDecodeBus.powered (env (Nat.pred k))=true /\
 launch (fst(s(Nat.pred k))) (fst(s k)) i q.
Lemma claim env s i q k:born env s i q k -> claimed env s i q k.
Proof. intros (A&B&C&_);exact (conj A (conj B C)). Qed.
Definition clash env s q p:=exists k i l,(14<=i<18 /\ 14<=l<18)%nat /\
 blocked env s i q k p /\ claimed env s l q p.
Lemma restrict env s i q k p t: blocked env s i q k p -> (k<t<=p)%nat -> blocked env s i q k t.
Proof.
 intros (A&B&C&D) T. split;[exact A|]. split;[exact B|]. split;[lia|].
 intros u U. apply D;lia.
Qed.
Lemma ordered env s i l q k r p t:
 (14<=i<18 /\ 14<=l<18 /\ k<=t<p)%nat ->
 blocked env s i q k p -> blocked env s l q r t -> k<>r ->
 exists u,(k<=u<p)%nat /\ clash env s q u.
Proof.
 intros [I [U T]] K R N. pose proof (proj1 (proj2 (proj2 R))) as X.
 destruct (Nat.lt_ge_cases k r) as [J|J].
 - exists r. split;[lia|]. exists k,i,l. split;[auto|].
   exact (conj (restrict _ _ _ _ _ _ r K ltac:(lia)) (claim _ _ _ _ _ (proj1 R))).
 - exists k. split;[lia|]. exists r,l,i. split;[auto|].
   exact (conj (restrict _ _ _ _ _ _ k R ltac:(lia)) (claim _ _ _ _ _ (proj1 K))).
Qed.
Section Circuit.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma one i l q k:
 (14<=i<18 /\ 14<=l<18 /\ k<=h)%nat -> claimed env s i q k -> claimed env s l q k -> i=l.
Proof.
 intros [I [U T]] [K [_ [_ [A B]]]] [_ [_ [_ [C D]]]].
 destruct k as [|k];[lia|]. destruct (Nat.eq_dec i l) as [E|E];[exact E|].
 exfalso. apply (NpcDeepLdIqRpUnique.direct _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L T)
   ltac:(intros a b P;apply N;lia) ltac:(lia) I A).
 exists l. split;[exact U|]. split;[congruence|]. exact (conj C (eq_trans D (eq_sym B))).
Qed.
Lemma dc i q k:(14<=i<18 /\ k<=h)%nat -> 0<=q<64 -> claimed env s i q k ->
 NpcDeepLdKeep.state (fst(s k)) q=2 /\ PipelineWriteDc.command (fst(s k)) q.
Proof.
 intros [I J] Q [T [R [F [V O]]]]. destruct k as [|k];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L J) as P.
 assert (U:StqFastTypeQPlain.no_atomic s (S k)) by (intros a b D;apply N;lia).
 pose proof (NpcDeepLdIqRpTarget.pipe _ _ _ _ _ P U ltac:(lia) I V R) as X. rewrite O in X.
 split;[exact X|]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 refine (PipelineWriteTrigger.match_request _ _ _ _ H Q I V O
    (NpcDeepLdIqRpUnique.direct _ _ _ _ _ P U ltac:(lia) I V) _
    (PipelineDcw.fired _ _ _ _ _ P I F) X).
 assert (Y:ReadZero.id (PipelineWriteEpoch.tag i)=PipelineEpoch.epoch i).
 { assert (E:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct E as [->|[->|[->| ->]]];reflexivity. }
 unfold PipelineWriteTrigger.epoch. rewrite Y,(PipelineEpoch.fired _ _ _ _ _ P I),O. reflexivity.
Qed.
End Circuit.
End PipelineWriteContest.
