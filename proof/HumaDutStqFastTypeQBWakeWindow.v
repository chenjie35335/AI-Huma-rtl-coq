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

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import StqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime
 HumaDutStqFastTypeQBFwdTime HumaDutStqDataForward.

From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBWakeIssue.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqFastTypeQBFwdTime StqDataForward.
Module StqFastTypeQBWakeWindow.
Lemma compete s k v t p q:
 once s k v t -> (k<=p<t /\ k<=q<t)%nat -> busy (fst(s p)) v -> busy (fst(s q)) v -> p=q.
Proof.
 intros [A _] T X Y. destruct (Nat.lt_trichotomy p q) as [G|[G|G]];[|assumption|];exfalso.
 - exact (proj2 (proj2 (A p ltac:(lia) X)) q ltac:(lia) Y).
 - exact (proj2 (proj2 (A q ltac:(lia) Y)) p ltac:(lia) X).
Qed.
Theorem prior init env s t a k v q :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat -> v<>0 ->
 ready env s a t -> quiet s (S a) t v ->
 fast (fst(s(S q))) v=true -> pressure s (S q) v t -> pressure s k v t -> once s k v t.
Proof.
 intros L C T V R Q F P P0.
 assert (Y:forall r,(a<r<t)%nat -> ready env s r t) by (intros r A p B;apply R;lia).
 assert (U:forall r,(a<r<t)%nat -> quiet s r t v) by (intros r A p B;apply Q;lia).
 assert (D:forall r,(a<r<t)%nat -> fast (fst(s r)) v=true -> pressure s r v t -> once s r v t).
 { intros r A E W. apply (StqFastTypeQBHeldSeedOnce.reduce init env s r v t L C ltac:(lia) V
    (proj1 (R (Nat.pred r) ltac:(lia))) (Y r A) W (U r A)).
   intros n U0;exact E. }
 destruct (Nat.eq_dec (S q) k) as [<-|Lt];[apply D;auto;lia|].
 pose proof (D (S q) ltac:(lia) F P) as W.
 destruct (StqFastTypeQBWakeIssue.issue _ _ _ (S q) _ _ L ltac:(lia) (Y (S q) ltac:(lia)) P F) as (u&H&G&n&z&I).
 destruct (fast (fst(s k)) v) eqn:E;[apply D;auto;lia|].
 split;[|congruence]. intros p A B.
 assert (X:busy (fst(s u)) v) by (exists n,z;now left).
 pose proof (compete _ _ _ _ u p W ltac:(lia) X B) as J.
 assert (u=k) by lia. congruence.
Qed.
End StqFastTypeQBWakeWindow.
