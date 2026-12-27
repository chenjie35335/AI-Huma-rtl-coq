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

From Huma Require Import HumaDutPipelineWriteWindow HumaDutPipelineWriteCross HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutPipelineWriteKilled HumaDutPipelineWriteDc
 HumaDutPipelineWriteCross HumaDutPipelineWriteRs HumaDutNpcDeepLdIqS2Origin
 HumaDutStqFastTypeQPlain.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineWriteChain.
Import PipelineWriteChain.
Module PipelineWriteDescent.
Section Circuit.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma overlap k p i l q t:
 (14<=i<18 /\ 14<=l<18 /\ k<=t<p /\ p<=h)%nat ->
 blocked env s i q k p -> claimed env s l q t ->
 (i=l -> k=t -> False) -> exists u,(k<=u<p)%nat /\ clash env s q u.
Proof.
 intros [I [U [T P]]] K B E.
 destruct (Nat.eq_dec k t) as [Y|Y].
 - subst t. exfalso. exact (E (one _ _ _ _ L N i l q k ltac:(lia) (claim _ _ _ _ _ (proj1 K)) B) eq_refl).
 - exists t. split;[lia|]. exists k,i,l. split;[auto|].
   exact (conj (restrict _ _ _ _ _ _ t K ltac:(lia)) B).
Qed.
Lemma descend k p i q t:
 (14<=i<18 /\ k<=t<p /\ p<=h)%nat -> 0<=q<64 ->
 blocked env s i q k p -> PipelineWriteDc.returned (fst(s t)) q=true ->
 exists u,(k<=u<p)%nat /\ clash env s q u.
Proof.
 intros [I [T P]] Q K M. pose proof (proj1 (proj1 K)) as J.
 destruct t as [|t];[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as B.
 destruct (Frame.at_edge _ _ _ _ B) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q M) as (l&U&A&C&E&_).
 destruct (NpcDeepLdIqS2Origin.source _ _ _ _ l q B U (conj A (conj C E))) as [[Y V]|(T0&D&_&G&X)].
 - destruct (PipelineWriteSpell.cell _ _ _ _ _ _ B U ltac:(lia) V) as [F|[W [r R]]].
   + apply (overlap k p i l q (S t) ltac:(lia) K (claim _ _ _ _ _ F)).
     intros -> ->. rewrite (proj1 (proj2 K)) in Y. discriminate Y.
   + apply (ordered _ _ i l q k r p (S t) ltac:(lia) K R).
     intros Z. subst r. pose proof (one _ _ _ _ L N i l q k ltac:(lia)
       (claim _ _ _ _ _ (proj1 K)) (claim _ _ _ _ _ (proj1 R))) as D.
     subst l. destruct (proj1 (proj2 (proj2 (proj2 K)) (S t) T)) as [[V0 _]|[_ V0]].
     * rewrite V0 in W. discriminate W.
     * rewrite V0 in Y. discriminate Y.
 - pose proof (proj2 (proj2 (proj2 (proj2 K)) (S t) T)) as V.
   assert (F:claimed env s l q (S t)) by (split;[lia|exact (conj V X)]).
   apply (overlap k p i l q (S t) ltac:(lia) K F).
   intros -> ->. pose proof (proj2 (proj2 (proj2 (proj1 K))) D) as R.
   cbn [Nat.pred] in R. rewrite R in G. discriminate G.
Qed.
Definition loss q p:=exists k i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u<t /\ t<p)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\ NpcDeepLdFlush.killed (fst(s u)) q=true /\
 (forall b,(k<=b<t)%nat -> ~PipelineWriteWindow.interrupt (fst(s b)) q).
Theorem earliest q p: 0<=q<64 -> (p<=h)%nat -> clash env s q p ->
 exists r,(r<=p)%nat /\ loss q r /\ continuous s q r p.
Proof.
 intro Q. induction p using lt_wf_ind.
 intros P (k&i&l&[I U]&K&R). pose proof (proj1 (proj2 (proj2 K))) as T.
 pose proof (proj1 (proj1 K)) as J.
 destruct (dc _ _ _ _ L N i q k ltac:(lia) Q (claim _ _ _ _ _ (proj1 K))) as [X A].
 pose proof (proj1 (dc _ _ _ _ L N l q p ltac:(lia) Q R)) as Y.
 destruct (PipelineWriteCross.earlier s k p q
   (PipelineWriteWindow.crossing _ _ _ _ L N k p q ltac:(lia) Q X A Y)) as (t&W&[M|M]&Z).
 - destruct (descend k p i q t ltac:(lia) Q K M) as (u&G&B).
   destruct (H _ (proj2 G) ltac:(lia) B) as (r&V&F&O). exists r. split;[lia|]. split;[exact F|].
   apply (joined _ _ _ u _ O). intros y Z1. apply (segment _ _ _ _ _ _ I K);lia.
 - destruct (PipelineWriteKilled.forced _ _ _ _ k t q L N ltac:(lia) Q X A Z M) as (u&G&[B|B]).
   + exists p. split;[lia|]. split;[|intros y Z1;lia]. exists k,i,l,t,u. split;[lia|].
     exact (conj K (conj R (conj M (conj B Z)))).
   + pose proof (proj2 (proj2 (proj2 (proj2 K)) (S u) ltac:(lia))) as F.
     cbn [Nat.pred] in F. rewrite F in B. discriminate B.
Qed.
Theorem first q p: 0<=q<64 -> (p<=h)%nat -> clash env s q p ->
 exists r,(r<=p)%nat /\ loss q r.
Proof. intros Q T C. destruct (earliest _ _ Q T C) as (r&R&F&_). exists r. auto. Qed.
End Circuit.
End PipelineWriteDescent.
