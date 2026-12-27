From Stdlib Require Import Arith Lia Bool.
Module PipelineOrigin.
Section Stage.
Context {A:Type}.
Variables run take:nat->bool.
Variables input state:nat->option A.
Definition window j b :=
 b<j /\ run b=true /\ take b=true /\
 forall a,b<a<j -> run a=true /\ take a=false.
Hypothesis boot:state 0=None.
Hypothesis edge:forall a,state (S a)=
 if run a then (if take a then input a else state a) else None.
Theorem exact_source j x : state j=Some x <->
 exists b,window j b /\ input b=Some x.
Proof.
 induction j as [|j IH].
 - rewrite boot. split;[discriminate|intros (b&[B _]&_);lia].
 - rewrite edge. split.
   + destruct (run j) eqn:P;[|discriminate].
     destruct (take j) eqn:T;intro H.
     * exists j. split;[unfold window;repeat split;auto;lia|exact H].
     * destruct (proj1 IH H) as (b&(B&R&K&F)&V).
       exists b. split;[|exact V]. split;[lia|].
       split;[exact R|]. split;[exact K|]. intros a U.
       destruct (Nat.eq_dec a j) as [->|N];[exact (conj P T)|apply F;lia].
   + intros (b&(B&R&K&F)&V).
     destruct (Nat.eq_dec b j) as [->|N];[now rewrite R,K|].
     destruct (F j ltac:(lia)) as [P T]. rewrite P,T. apply IH.
     exists b. split;[|exact V]. split;[lia|].
     split;[exact R|]. split;[exact K|]. intros;apply F;lia.
Qed.
End Stage.
Lemma unique run take j b c : window run take j b -> window run take j c -> b=c.
Proof.
 intros (B&_&T&F) (C&_&U&G).
 destruct (Nat.lt_trichotomy b c) as [H|[H|H]];[|exact H|].
 - destruct (F c ltac:(lia));congruence.
 - destruct (G b ltac:(lia));congruence.
Qed.
End PipelineOrigin.
