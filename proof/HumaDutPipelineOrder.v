From Stdlib Require Import Arith Lia.
Module PipelineOrder.
Definition link := nat -> nat -> Prop.
Definition ordered (R:link) :=
 forall a b t u, a<b -> R a t -> R b u -> t<u.
Definition chain (R S:link) : link := fun a t => exists k,R a k /\ S k t.
Definition delay (n:nat) : link := fun a t => a=n+t.
Lemma fixed n : ordered (delay n).
Proof. unfold ordered,delay. intros. lia. Qed.
Lemma compose R S : ordered R -> ordered S -> ordered (chain R S).
Proof.
 intros X Y a b t u A [k [B C]] [l [D E]].
 exact (Y k l t u (X a b k l A B D) C E).
Qed.
Lemma once R : ordered R -> forall a b t,R a t -> R b t -> a=b.
Proof.
 intros X a b t A B. destruct (Nat.lt_trichotomy a b) as [L|[L|L]].
 - exact (False_rect _ (Nat.lt_irrefl t (X a b t t L A B))).
 - exact L.
 - exact (False_rect _ (Nat.lt_irrefl t (X b a t t L B A))).
Qed.
End PipelineOrder.
