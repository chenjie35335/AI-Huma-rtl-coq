From Coq Require Import ZArith Bool Lia.
Local Open Scope Z_scope.
Module FifoHistory.
(* Capacity n and counter modulus 2*n. No memory initialization or
   no-overflow premise. Reset changes the pointers but need not clear data. *)
Definition valid n (seen:Z->Prop) r w c :=
 w=(r+c) mod n /\ forall i,0<=i<c -> seen ((r+i) mod n).
Lemma ring n x : 0<n -> (x mod (2*n)) mod n=x mod n.
Proof.
 intro P. pose proof (Z.div_mod x (2*n) ltac:(lia)).
 replace x with (x mod (2*n)+x/(2*n)*2*n) at 2 by nia.
 now rewrite Z.mod_add by lia.
Qed.
Lemma step n (seen later:Z->Prop) r w c (clear push take:bool) :
 0<n -> 0<=c -> valid n seen r w c ->
 (take=true -> clear=false /\ (c<>0 \/ push=true)) ->
 (forall q,seen q \/ (push=true /\ q=w) -> later q) ->
 valid n later (if clear then w else (r+Z.b2z take) mod n)
   ((w+Z.b2z push) mod n)
   (((if clear then 0 else c)+Z.b2z push-Z.b2z take) mod (2*n)).
Proof.
 intros N C [A F] K U.
 set (base:=if clear then w else r).
 set (z:=if clear then 0 else c).
 set (a:=Z.b2z take). set (b:=Z.b2z push).
 assert (I:0<=a<=z+b).
 { unfold a,z,b. destruct take.
   - destruct (K eq_refl) as [-> [D|D]];[destruct push|rewrite D];cbn;lia.
   - destruct clear,push;cbn;lia. }
 assert (V:0<=b<=1) by (unfold b;destruct push;cbn;lia).
 assert (W:w=(base+z) mod n).
 { unfold base,z. destruct clear;[rewrite Z.add_0_r,A,Z.mod_mod by lia;reflexivity|exact A]. }
 assert (H:(if clear then w else (r+a) mod n)=(base+a) mod n).
 { unfold base. destruct clear;[|reflexivity].
   assert (a=0) by (unfold a;destruct take;[discriminate (proj1 (K eq_refl))|reflexivity]).
   rewrite H,Z.add_0_r,A,Z.mod_mod by lia. reflexivity. }
 rewrite H. split.
 - rewrite W,!Z.add_mod_idemp_l by lia. symmetry.
   rewrite Z.add_mod by lia. rewrite ring, <- Z.add_mod by lia. f_equal. lia.
 - intros i J. rewrite Z.add_mod_idemp_l by lia.
   replace (base+a+i) with (base+(a+i)) by lia. apply U.
   destruct (Z_lt_ge_dec (a+i) z) as [D|D].
   + left. unfold base,z in *. destruct clear;[lia|apply F;lia].
   + right. assert (M:(z+b-a) mod (2*n)<=z+b-a) by (apply Z.mod_le;lia).
     split.
     * unfold b in *. destruct push;[reflexivity|cbn [Z.b2z] in *;lia].
     * rewrite W. replace (a+i) with z by lia. reflexivity.
Qed.
Section Trace.
Variables (n:Z) (legal:nat->Prop) (seen:nat->Z->Prop) (r w c:nat->Z)
          (powered clear push take:nat->bool).
Hypothesis positive:0<n.
Hypothesis prefix:forall j,legal (S j)->legal j.
Hypothesis reset:legal O -> powered O=false.
Hypothesis signals:forall j,legal j -> 0<=c j /\
 (take j=true -> clear j=false /\ (c j<>0 \/ push j=true)).
Hypothesis data:forall j,(0<j)%nat -> legal (S j) ->
 forall q,seen j q \/ (push j=true /\ q=w j) -> seen (S j) q.
Hypothesis transition:forall j,legal (S j) ->
 c (S j)=(if powered j then ((if clear j then 0 else c j)+Z.b2z (push j)-Z.b2z (take j)) mod (2*n) else 0) /\
 r (S j)=(if powered j then if clear j then w j else (r j+Z.b2z (take j)) mod n else 0) /\
 w (S j)=(if powered j then (w j+Z.b2z (push j)) mod n else 0).
Theorem maintained j:legal (S j) -> valid n (seen (S j)) (r (S j)) (w (S j)) (c (S j)).
Proof.
 induction j as [|j IH];intro L;pose proof (prefix _ L) as P;
 destruct (transition _ L) as [C [R W]];rewrite C,R,W.
 - rewrite (reset P). split;[rewrite Z.add_0_r,Z.mod_0_l by lia;reflexivity|lia].
 - destruct (powered (S j)).
   + exact (step _ _ _ _ _ _ _ _ _ positive (proj1 (signals _ P)) (IH P)
       (proj2 (signals _ P)) (data (S j) ltac:(lia) L)).
   + split;[rewrite Z.add_0_r,Z.mod_0_l by lia;reflexivity|lia].
Qed.
End Trace.
End FifoHistory.
