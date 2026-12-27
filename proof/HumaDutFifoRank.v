From Stdlib Require Import ZArith Lia.
From Huma Require Import HumaDutFifoOrder.
Local Open Scope Z_scope.
Module FifoRank.
Fixpoint count (pop:nat->bool) k : Z :=
 match k with O=>0 | S j=>count pop j+Z.b2z (pop j) end.
Import FifoOrder.
Section Trace.
Variables (n:Z) (r c:nat->Z) (mem:nat->Z->option nat) (push pop:nat->bool).
Let offered := item n r c mem push.
Lemma prior b j t : (t<=b<=j)%nat ->
 (forall k i,(b<=k<j)%nat -> row n r c mem (S k) i t ->
   offered k (i+Z.b2z (pop k)) t) ->
 forall i,offered j i t -> offered b (i+count pop j-count pop b) t.
Proof.
 induction j as [|j IH];intros B P i O0.
 - assert (b=O) by lia. subst b. replace (i+count pop O-count pop O) with i by lia. exact O0.
 - destruct (Nat.eq_dec b (S j)) as [->|D].
   + replace (i+count pop (S j)-count pop (S j)) with i by lia. exact O0.
   + destruct O0 as [R|(_&_&E)];[|lia].
     pose proof (IH ltac:(lia) (fun k h K=>P k h ltac:(lia)) _ (P j i ltac:(lia) R)) as A.
     cbn [count]. replace (i+(count pop j+Z.b2z (pop j))-count pop b)
       with (i+Z.b2z (pop j)+count pop j-count pop b) by lia. exact A.
Qed.
End Trace.
End FifoRank.
