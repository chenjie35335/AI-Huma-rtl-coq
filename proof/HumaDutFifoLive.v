From Stdlib Require Import ZArith Bool Lia.
Local Open Scope Z_scope.
From Huma Require Import HumaDutFifoOrder.
Module FifoLive.
Import FifoOrder.
Section Queue.
Variables (n:Z) (legal:nat->Prop) (r w c:nat->Z) (mem:nat->Z->option nat)
          (powered clear push take:nat->bool).
Hypothesis positive:0<n.
Hypothesis prefix:forall j,legal (S j)->legal j.
Hypothesis reset:legal O -> powered O=false.
Hypothesis shape:forall j,legal (S j) -> 0<=c (S j)<n /\
 w (S j)=(r (S j)+c (S j)) mod n.
Hypothesis data:forall j q,mem (S j) q=
 if push j && (q=?w j) then Some j else mem j q.
Hypothesis transition:forall j,legal (S j) ->
 c (S j)=(if powered j then ((if clear j then 0 else c j)+Z.b2z (push j)-Z.b2z (take j)) mod (2*n) else 0) /\
 r (S j)=(if powered j then if clear j then w j else (r j+Z.b2z (take j)) mod n else 0) /\
 w (S j)=(if powered j then (w j+Z.b2z (push j)) mod n else 0).
Hypothesis permit:forall j,legal (S j) -> take (S j)=true ->
 clear (S j)=false /\ (c (S j)<>0 \/ push (S j)=true).
Let slot:=row n r c mem.
Let offered:=item n r c mem push.
Let pop:=out n r c mem push take.
Hypothesis filled:forall j,legal (S j) -> forall i,0<=i<c (S j) -> exists t,slot (S j) i t.
Lemma forward k i t : legal (S k) -> (0<k)%nat ->
 powered k=true -> clear k=false -> offered k i t ->
 pop k t \/ exists h,slot (S k) h t.
Proof.
 intros L K E C I. destruct k as [|m];[lia|]. set (k:=S m) in *.
 destruct (shape m (prefix k L)) as [B W]. change (0<=c k<n) in B.
 set (z:=Z.b2z (take k)).
 assert (U:0<=i<c k+Z.b2z (push k)).
 { destruct I as [[R _]|(J&P&_)].
   - destruct (push k);cbn [Z.b2z];lia.
   - rewrite P. change (0<=c k<n) in B. cbn [Z.b2z]. lia. }
 destruct (Z_lt_ge_dec i z) as [A|A].
 - left. unfold z in A. destruct (take k) eqn:T;cbn in A;[|lia].
   replace i with 0 in I by lia. exact (conj T I).
 - right. assert (R:0<=i-z<c (S k)).
   { rewrite (proj1 (transition _ L)),E,C. fold z.
     assert (0<=z<=1) by (unfold z;destruct (take k);cbn;lia).
     destruct (push k);cbn [Z.b2z] in U|-*;rewrite Z.mod_small;lia. }
   destruct (filled _ L _ R) as [u V].
   pose proof (prior n legal r w c mem powered clear push take positive prefix shape data
     transition permit k L K _ _ V) as X.
   rewrite C in X. fold z in X. replace (i-z+z+0) with i in X by lia.
   assert (u=t).
   { destruct I as [[Y D]|(Y&D&G)],X as [[Z F]|(Z&F&H)];congruence || lia. }
   subst. eauto.
Qed.
Theorem delivered a b u : legal (S b) -> (0<a<S b)%nat ->
 push a=true -> (forall k,(a<=k<S b)%nat -> powered k=true /\ clear k=false) ->
 pop (S b) u -> (a<u)%nat -> exists k,(a<=k<S b)%nat /\ pop k a.
Proof.
 intros L B P H Y T.
 assert (D:forall j,(a<=j<=S b)%nat -> legal j ->
  (exists k,(a<=k<j)%nat /\ pop k a) \/ exists i,offered j i a).
 { induction j as [|j IH];intros J G;[lia|].
   destruct (Nat.eq_dec a (S j)) as [->|N].
   - right. exists (c (S j)). right;auto.
   - destruct (IH ltac:(lia) (prefix _ G)) as [(k&M&Q)|(i&I)].
     + left. exists k. split;[lia|exact Q].
     + destruct (H j ltac:(lia)) as [E C].
       destruct (forward _ _ _ G ltac:(lia) E C I) as [V|(h&V)].
       * left. exists j. split;[lia|exact V].
       * right. exists h. left. exact V. }
 destruct (D (S b) ltac:(lia) L) as [A|(i&I)];[exact A|].
 pose proof (maintained n legal r w c mem powered clear push take positive prefix reset shape data transition permit b L) as M.
 destruct Y as [_ Y].
 destruct (Z_lt_ge_dec 0 i).
 - pose proof (proj1 (proj2 (batch _ _ _ _ _ _ _ M)) _ _ _ _ Y I l). lia.
 - destruct I as [[Q X]|(Q&X&Z)];[|lia]. assert (i=0) by lia. subst i.
   destruct Y as [[A V]|(A&V&Z)];[assert (u=a) by congruence;lia|lia].
Qed.
End Queue.
End FifoLive.
