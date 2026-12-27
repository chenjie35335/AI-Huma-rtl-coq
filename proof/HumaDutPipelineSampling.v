From Stdlib Require Import Arith Lia List.
From Huma Require Import HumaDutPipelineOrigin.
Module PipelineSampling.
Import PipelineOrigin.
(* A stalled consumer can see one sample several times. *)
Definition ordered (R:nat->nat->Prop) :=
 forall j k a b,j<=k -> R j a -> R k b -> a<=b.
Lemma stage run take : ordered (window run take).
Proof.
 intros j k a b J (A&_&T&_) (B&_&_&H).
 destruct (le_lt_dec a b);[assumption|].
 destruct (H a ltac:(lia));congruence.
Qed.
Fixpoint sources (stages:list ((nat->bool)*(nat->bool))) (j a:nat) : Prop :=
 match stages with
 | nil => j=a
 | (run,take)::rest => exists b,window run take j b /\ sources rest b a
 end.
Theorem pipeline stages : ordered (sources stages).
Proof.
 induction stages as [|[run take] rest IH].
 - unfold ordered. simpl. intros;lia.
 - intros j k a b J (x&X&A) (y&Y&B).
   exact (IH x y a b (stage run take j k x y J X Y) A B).
Qed.
Corollary deterministic stages j a b :
 sources stages j a -> sources stages j b -> a=b.
Proof.
 intros A B. apply Nat.le_antisymm;apply (pipeline stages j j);auto.
Qed.
End PipelineSampling.
