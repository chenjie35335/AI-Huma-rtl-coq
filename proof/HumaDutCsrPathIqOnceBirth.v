From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge.
From Huma Require Import HumaDutCsrPathRefGap HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutStateNextReusedTag.

Module CsrPathIqOnceBirth.
Import StateNextPoolHistory StateNextPushEvent CsrPathRefGap CsrPathRefEdge.
Definition birth env s q z v a :=
 (seed env a v q /\ z=8%nat) \/
 (write_back env s a v q /\ exists h,z=S h /\ action (fst(s q)) h a v).
Definition active env q j:=forall x,(q<x<=j)%nat -> ExDivTrace.rst env x=true.
Definition between (q z j i u h:nat):=
 (q<=u<=j /\ h<8 /\ (q=u -> z<=h) /\ (u=j -> h<i))%nat.
Definition silent (s:nat->IFF) q z j i v:=forall u h,between q z j i u h -> untouched (fst(s u)) v h.
Lemma start init env s q p a v : DutTrace.legal init env s q -> 0<=a<128 ->
 last env s a v p q -> exists z,birth env s q z v a.
Proof.
 intros L A (_&[X|X]&_);[exists 8%nat;left;auto|].
 destruct (proj1 (write_iff _ _ _ _ _ _ L A) X) as (_&h&W). exists (S h);right;split;[exact X|eauto].
Qed.
Lemma after env s q z j i a v:(q<j)%nat -> (i<=8)%nat -> 0<=a<128 ->
 birth env s q z v a -> (guarded env s q j i v a <-> silent s q z j i v).
Proof.
 intros Q I A D. split.
 - intros [[F G] W] u h H. unfold between in H.
   destruct (Nat.eq_dec u j) as [->|];[apply G;lia|].
   destruct (Nat.eq_dec q u) as [<-|];[|apply F;lia].
   destruct D as [[_ B]|[X [b [E V]]]];[lia|]. apply (W X _ V);lia.
 - intros F. split.
   + split;[intros u K h H;apply F;unfold between;lia|intros h H;apply F;unfold between;lia].
   + intros X h H b B. apply F. unfold between.
     destruct D as [[[U _] _]|[_ [c [E W]]]].
     * destruct X as [K _];congruence.
     * pose proof (proj1 (singleton _ _ _ _ _ _ A W H)). lia.
Qed.
Lemma truncate s q z j i v u h:silent s q z j i v -> between q z j i u h -> silent s q z u h v.
Proof. unfold silent,between. intros F B x y D. apply F;lia. Qed.
Lemma zero init env s j i q z v a :
 DutTrace.legal init env s j -> (i<=8)%nat -> (q<=j)%nat -> (q=j -> (z<=i)%nat) ->
 0<v<128 -> 0<=a<128 -> ExDivTrace.rst env j=true ->
 birth env s q z v a -> active env q j -> silent s q z j i v ->
 refs (fst(s j)) v i=0.
Proof.
 intros L I Q Z V A R B F G.
 destruct (Nat.eq_dec q j) as [->|D].
 - destruct B as [[[X _] _]|[X [h [-> (U&M&_&T)]]]];[congruence|].
   rewrite (unchanged _ _ (S h) i ltac:(lia) ltac:(intros b H;apply (G j b);unfold between;lia)).
   pose proof (proj2 (proj1 (StateNextReusedTag.on_trace _ _ _ _ h L U) M)) as W.
   cbv zeta in W. rewrite T in W. unfold refs. rewrite W,Z.sub_diag;reflexivity.
 - refine (CsrPathRefGap.zero _ _ _ q j i v (S q) a L ltac:(lia) A ltac:(lia) ltac:(lia)
     _ ltac:(intros;apply F;lia) (proj2 (after env s q z j i a v ltac:(lia) I A B) G)).
   split;[lia|]. split;[destruct B as [[M _]|[M _]];auto|intros x U;lia].
Qed.
End CsrPathIqOnceBirth.
