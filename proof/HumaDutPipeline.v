From Stdlib Require Import Bool Arith Lia.
Module Pipeline.
(* The observation can be a flop at j+1 or its combinational input at j.
   The reset branch needs no invariant on the initial contents. *)
Theorem stage (legal good:nat->Prop) (run take:nat->bool)
 (prefix:forall j,legal (S j)->legal j)
 (boot:legal 0->run 0=false)
 (edge:forall j,legal j ->
    (if run j then exists h,j=S h /\ (take j=false -> good h) else True) ->
    good j) :
 forall j,legal j->good j.
Proof.
 induction j as [|j IH];intro L;apply edge;try exact L.
 - rewrite (boot L). exact I.
 - destruct (run (S j));[|exact I]. exists j. split;[reflexivity|].
   intros _. exact (IH (prefix j L)).
Qed.
(* Hold the observable fields, including projections of packed words. *)
Theorem stable {A:Type} (same:A->A->Prop)
 (refl:forall a,same a a) (trans:forall a b c,same a b->same b c->same a c)
 (legal:nat->Prop) (data:nat->A) (stall:nat->Prop)
 (prefix:forall j,legal (S j)->legal j)
 (hold:forall j,legal (S j)->stall j->same (data (S j)) (data j))
 a b : legal b -> a<=b -> (forall j,a<=j<b -> stall j) -> same (data b) (data a).
Proof.
 induction b as [|b IH];intros L B S0.
 - assert (a=0) by lia. subst. apply refl.
 - destruct (Nat.eq_dec a (S b)) as [->|N];[apply refl|].
   eapply trans;[apply hold;[exact L|apply S0;lia]|].
   apply IH;[apply prefix;exact L|lia|intros;apply S0;lia].
Qed.
End Pipeline.
