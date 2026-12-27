From Stdlib Require Import ZArith Bool Lia.
Local Open Scope Z_scope.
Module FifoOrder.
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
(* Include an incoming item at index c. The consumer can bypass the RAM
   if it takes that item at index zero in the same cycle. *)
Definition row j i t := 0<=i<c j /\ mem j ((r j+i) mod n)=Some t.
Definition item j i t := row j i t \/ (i=c j /\ push j=true /\ t=j).
Definition out j t := take j=true /\ item j 0 t.
Definition ordered j :=
 (forall i t,row j i t -> (t<j)%nat) /\
 (forall i h t u,row j i t -> row j h u -> i<h -> (t<u)%nat) /\
 (forall a t,(0<a<j)%nat -> out a t -> (t<=a)%nat /\
    forall i u,row j i u -> (t<u)%nat).
Lemma batch j : ordered j ->
 (forall i t,item j i t -> (t<=j)%nat) /\
 (forall i h t u,item j i t -> item j h u -> i<h -> (t<u)%nat) /\
 (forall a t,(0<a<j)%nat -> out a t -> (t<=a)%nat /\
    forall i u,item j i u -> (t<u)%nat).
Proof.
 intros (B&O&F). split.
 - intros i t [R|(_&_&->)];[specialize (B _ _ R);lia|lia].
 - split.
   + intros i h t u [R|[E _]] [S0|(H&_&->)] I.
     * exact (O _ _ _ _ R S0 I).
     * exact (B _ _ R).
     * destruct S0 as [D _];lia.
     * lia.
   + intros a t A T. destruct (F _ _ A T) as [Y Z]. split;[exact Y|].
     intros i u [R|(_&_&->)];[exact (Z _ _ R)|lia].
Qed.
Hypothesis permit:forall j,legal (S j) -> take (S j)=true ->
 clear (S j)=false /\ (c (S j)<>0 \/ push (S j)=true).
Lemma prior j : legal (S j) -> (0<j)%nat ->
 forall i t,row (S j) i t -> item j (i+Z.b2z (take j)+(if clear j then c j else 0)) t.
Proof.
 intros L J i t [I T]. destruct (transition _ L) as [C [R W]].
 destruct j as [|k];[lia|]. pose proof (prefix _ L) as P.
 destruct (shape _ P) as [S0 D]. pose proof (permit _ P) as U.
 set (j:=S k) in *. rewrite C in I. rewrite R,data in T.
 destruct (powered j);[|lia].
 set (a:=Z.b2z (take j)) in *. set (b:=Z.b2z (push j)) in *.
 assert (A:0<=a<=1) by (unfold a;destruct (take j);cbn;lia).
 assert (B:0<=b<=1) by (unfold b;destruct (push j);cbn;lia).
 set (h:=i+a+(if clear j then c j else 0)).
 assert (H:0<=h<c j+b).
 { unfold h. destruct (clear j) eqn:E.
   - assert (a=0) by (unfold a;destruct (take j);[destruct (U eq_refl);congruence|reflexivity]).
     rewrite Z.mod_small in I by lia. lia.
   - assert (0<=c j+b-a).
     { unfold a,b. destruct (take j);[destruct (proj2 (U eq_refl)) as [X|X];[destruct (push j)|rewrite X]|destruct (push j)];cbn;lia. }
     rewrite Z.mod_small in I by lia. lia. }
 assert (M:((if clear j then w j else (r j+a) mod n)+i) mod n=(r j+h) mod n).
 { unfold h. destruct (clear j) eqn:E.
   - assert (a=0) by (unfold a;destruct (take j);[destruct (U eq_refl);congruence|reflexivity]).
     rewrite D,Z.add_mod_idemp_l by lia. f_equal;lia.
   - rewrite Z.add_mod_idemp_l by lia. f_equal;lia. }
 rewrite M in T. destruct (Z.eq_dec h (c j)) as [E|N].
 - assert (X:push j=true) by (unfold b in H;destruct (push j);[reflexivity|cbn in H;lia]).
   rewrite E,<-D,X,Z.eqb_refl in T. inversion T. right. auto.
 - assert (X:((r j+h) mod n=?w j)=false).
   { apply Z.eqb_neq. rewrite D. intro Eq.
     pose proof (Z.div_mod (r j+h) n ltac:(lia)).
     pose proof (Z.div_mod (r j+c j) n ltac:(lia)).
     destruct (Z.lt_trichotomy ((r j+h)/n) ((r j+c j)/n)) as [Z|[Z|Z]];nia. }
   rewrite X,andb_false_r in T. left. split;[lia|exact T].
Qed.
Theorem maintained j : legal (S j) -> ordered (S j).
Proof.
 induction j as [|j IH];intro L;pose proof (prefix _ L) as P.
 - pose proof (proj1 (transition _ L)) as C. rewrite (reset P) in C.
   unfold ordered,row. split;[intros i t [I _];lia|split;[intros i h t u [I _];lia|intros a t A;lia]].
 - destruct (batch _ (IH P)) as (B&O&F).
   pose proof (prior _ L ltac:(lia)) as D. split.
   + intros i t T. pose proof (B _ _ (D _ _ T));lia.
   + split.
     * intros i h t u R T I. exact (O _ _ _ _ (D _ _ R) (D _ _ T) ltac:(lia)).
     * intros a t A T. destruct (Nat.eq_dec a (S j)) as [->|N].
       -- split;[exact (B _ _ (proj2 T))|]. intros i u R.
          apply (O _ _ _ _ (proj2 T) (D _ _ R)).
          pose proof (proj1 R). rewrite (proj1 T),(proj1 (permit _ P (proj1 T))). cbn [Z.b2z]. lia.
       -- destruct (F a t ltac:(lia) T) as [X G]. split;[exact X|].
          intros i u R. exact (G _ _ (D _ _ R)).
Qed.
Theorem chronological a j t u : legal (S j) -> (0<a<S j)%nat ->
 out a t -> out (S j) u -> (t<u)%nat.
Proof.
 intros L A T U. exact (proj2 (proj2 (proj2 (batch _ (maintained _ L))) a t A T) _ _ (proj2 U)).
Qed.
End Queue.
End FifoOrder.
