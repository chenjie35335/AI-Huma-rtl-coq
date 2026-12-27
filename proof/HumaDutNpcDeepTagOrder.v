From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutRobDoneCapacity.

Module NpcDeepTagOrder.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobEnqueue RobCapacity.
Lemma fresh d st n m : observed d st -> valid st -> bounded st ->
 WbRobEnqueue.targets st n m -> age st n=Done.count st+rank st m.
Proof.
 intros H V B [A X]. destruct (position d st H m A) as [U Y].
 unfold target in Y. assert (T:idx st (Done.count st+rank st m)=n) by (unfold idx;rewrite <-Y,X;lia).
 pose proof (relative st (Done.count st+rank st m) ltac:(unfold valid in V;unfold bounded in B;lia)) as G.
 now rewrite T in G.
Qed.
Lemma previous env s a q n :
 RobHistory.continuous env s a (S q) n -> (a<q)%nat -> RobHistory.continuous env s a q n.
Proof.
 intros [_ [C U]] A. split;[exact A|]. split;intros p P;[apply C|apply U];lia.
Qed.
Lemma ordered init env s q r n a b t m :
 DutTrace.legal init env s q -> branch env s q r a b -> branch env s q n t m ->
 age (fst(s q)) r<age (fst(s q)) n -> StqFastTypeQBOrder.younger a b t m.
Proof.
 induction q as [|q IH];intros L [C G] [D T] V.
 { destruct C as [A _]. lia. }
 pose proof (proj1 C) as A. pose proof (proj1 D) as B.
 destruct (proj1 (proj2 C) q ltac:(lia)) as (K&F&R).
 pose proof (proj2 (proj2 (proj1 (proj2 D) q ltac:(lia)))) as N.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (advance _ _ _ _ _ L K F R) as [[[M [Y [U _]]] _] [X _]].
 pose proof (proj1 (proj2 (advance _ _ _ _ _ L K F N))) as Z.
 assert (O:age (fst(s q)) r<age (fst(s q)) n) by lia.
 destruct (Nat.lt_ge_cases a t) as [J|J];[now left|].
 destruct (Nat.eq_dec a q) as [E|E].
 2:{ exact (IH P (conj (previous _ _ _ _ _ C ltac:(lia)) G)
      (conj (previous _ _ _ _ _ D ltac:(lia)) T) O). }
 subst a. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (fresh _ _ _ _ H Y U G) in O.
 destruct (Nat.eq_dec t q) as [E|E].
 - subst t. rewrite (fresh _ _ _ _ H Y U T) in O. right. split;[reflexivity|].
   destruct (Nat.lt_trichotomy b m) as [W|[W|W]];[exact W|subst m;lia|].
   pose proof (RobEnqueue.ordered _ _ _ W (proj2 (proj1 T))).
   unfold rank in O. lia.
 - destruct q;[lia|].
   pose proof (proj2 (proj2 (proj1 (proj2 D) q ltac:(lia)))) as R0.
   pose proof (proj1 (place _ _ Y R0)). destruct (position _ _ H _ (proj1 G)). lia.
Qed.
End NpcDeepTagOrder.
