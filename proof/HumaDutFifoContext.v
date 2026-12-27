From Stdlib Require Import ZArith Bool Lia.
From Huma Require Import HumaDutFifoHistory.
Local Open Scope Z_scope.
Module FifoContext.
Import FifoHistory.
(* An occupied row keeps the context of its writer. A flush discards old
   rows before accepting a simultaneous push, even if RAM is not reset. *)
Section Trace.
Variables (n:Z) (legal:nat->Prop) (seen:nat->Z->Prop) (r w c:nat->Z)
          (powered clear push take:nat->bool).
Hypothesis positive:0<n.
Hypothesis prefix:forall j,legal (S j)->legal j.
Hypothesis reset:legal O -> powered O=false.
Hypothesis signals:forall j,legal (S j) -> 0<=c (S j) /\
 (take (S j)=true -> clear (S j)=false /\ (c (S j)<>0 \/ push (S j)=true)).
Hypothesis data:forall j,(0<j)%nat -> legal (S j) -> powered j=true ->
 forall q,(clear j=false /\ seen j q) \/ (push j=true /\ q=w j) -> seen (S j) q.
Hypothesis transition:forall j,legal (S j) ->
 c (S j)=(if powered j then ((if clear j then 0 else c j)+Z.b2z (push j)-Z.b2z (take j)) mod (2*n) else 0) /\
 r (S j)=(if powered j then if clear j then w j else (r j+Z.b2z (take j)) mod n else 0) /\
 w (S j)=(if powered j then (w j+Z.b2z (push j)) mod n else 0).
Theorem maintained j:legal (S j) -> valid n (seen (S j)) (r (S j)) (w (S j)) (c (S j)).
Proof.
 induction j as [|j IH];intro L;pose proof (prefix _ L) as P;
 destruct (transition _ L) as [C [R W]];rewrite C,R,W.
 - rewrite (reset P). split;[rewrite Z.add_0_r,Z.mod_0_l by lia;reflexivity|lia].
 - destruct (powered (S j)) eqn:Power;[|split;[rewrite Z.add_0_r,Z.mod_0_l by lia;reflexivity|lia]].
   specialize (IH P). destruct (signals j P) as [N T].
   pose proof (data (S j) ltac:(lia) L Power) as D.
   destruct (clear (S j)) eqn:K.
   + refine (step n (fun _=>False) _ (r (S j)+c (S j)) (w (S j)) 0 true
       (push (S j)) (take (S j)) positive ltac:(lia) _ _ _).
     * split;[rewrite Z.add_0_r;exact (proj1 IH)|lia].
     * intro A. discriminate (proj1 (T A)).
     * intros q [F|Y];[contradiction|exact (D q (or_intror Y))].
   + refine (step n _ _ _ _ _ false (push (S j)) (take (S j)) positive N IH T _).
     intros q [Y|Y];apply D;auto.
Qed.
End Trace.
End FifoContext.
