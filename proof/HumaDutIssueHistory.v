From Stdlib Require Import Bool Arith Lia.
Module IssueHistory.
Section Row.
Variables (legal:nat->Prop) (live put:nat->bool).
Hypothesis prefix:forall j,legal (S j)->legal j.
(* put j writes the state observed at S j. Reset occupies edge zero. *)
Theorem latest (run:nat->Prop)
 (boot:legal 1 -> ~run 0)
 (prev:forall j,legal(S j)->live(S j)=true->run j /\ (put j=true \/ live j=true))
 k : legal k->0<k->live k=true->
 exists t, S(S t)<=k /\ (forall q,S(S t)<=q<k -> put q=false) /\
 put(S t)=true /\ forall q,S t<=q<k -> run q.
Proof.
 induction k as [|k IH]; intros L K Y;[lia|].
 destruct (prev k L Y) as [P Z].
 assert (N:0<k) by (destruct k;[exact (False_rect _ (boot L P))|lia]).
 destruct (put k) eqn:E.
 - destruct k as [|t];[lia|]. exists t. split;[lia|]. split;[intros;lia|].
   split;[exact E|]. intros q Q. replace q with (S t) by lia. exact P.
 - destruct Z as [D|D];[discriminate D|].
   destruct (IH (prefix _ L) N D) as (t&T&B&A&R).
   exists t. split;[lia|]. split.
   + intros q Q. destruct (Nat.eq_dec q k);[subst;exact E|apply B;lia].
   + split;[exact A|]. intros q Q. destruct (Nat.eq_dec q k);[subst;exact P|apply R;lia].
Qed.
Theorem retained (kept:nat->Prop)
 (prev:forall j,legal(S j)->live(S j)=true->put j=false->live j=true /\ kept j)
 a k : legal k -> (forall q,a<=q<k -> put q=false) -> live k=true ->
 forall q,a<=q<k -> kept q.
Proof.
 induction k as [|k IH];intros L B V q Q;[lia|].
 destruct (prev k L V (B k ltac:(lia))) as [Y P].
 destruct (Nat.eq_dec q k) as [->|E];[exact P|].
 refine (IH (prefix _ L) _ Y q ltac:(lia)). intros;apply B;lia.
Qed.
End Row.
End IssueHistory.
