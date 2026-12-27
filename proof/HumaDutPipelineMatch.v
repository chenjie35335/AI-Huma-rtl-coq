From Stdlib Require Import Arith Lia.
From Huma Require Import HumaDutPipelineOrder.
Module PipelineMatch.
Import PipelineOrder.
Section Routes.
Variables (left right:link) (start stop:nat).
Hypothesis L:ordered left.
Hypothesis R:ordered right.
Definition pair a t u:=start<=a<=stop /\ left a t /\ right a u.
(* At the first disagreement the earlier source cannot occur on the other
   path, even if a later transfer of the same PC is possible. *)
Hypothesis cover:forall a t u,pair a t u -> t<u ->
 exists b x,start<=b<=stop /\ left b x /\ right b t.
Hypothesis single:forall a t u,right a t -> right a u -> t=u.
Theorem le a t u : pair a t u -> u<=t.
Proof.
 revert t u. induction a as [a IH] using lt_wf_ind. intros t u P.
 destruct (Nat.lt_ge_cases t u) as [K|K];[|exact K].
 destruct (cover _ _ _ P K) as (b&x&B&X&Y).
 destruct P as [A [T U]].
 destruct (Nat.lt_trichotomy b a) as [H|[H|H]].
 - pose proof (IH b H _ _ (conj B (conj X Y))).
   pose proof (L b a x t H X T). lia.
 - subst b. pose proof (single a _ _ Y U). lia.
 - pose proof (R a b u t H U Y). lia.
Qed.
End Routes.
End PipelineMatch.
