From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero
 HumaDutWbRobTransition.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdIqFeed.

From Huma Require Import HumaDutNpcDeepLdIqStall.

From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutNpcDeepLdIqOperands HumaDutExLoadMux.
Module NpcDeepLdIqReads.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu NpcDeepLdIqPrf.
Lemma pair init env s q u :
 DutTrace.legal init env s q -> (u<6)%nat ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=source (fst(s q)) false u /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=source (fst(s q)) true u.
Proof.
 intros L U. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H R]].
 assert (K: NpcDeepLdIqFeed.left u=outp (lane false u) /\ NpcDeepLdIqFeed.right u=outp (lane true u)).
 { destruct u as [|[|[|[|[|[|u]]]]]];try (split;reflexivity);lia. }
 unfold NpcDeepLdIqFeed.src1,NpcDeepLdIqFeed.src2. rewrite (proj1 K),(proj2 K).
 split;apply (NpcDeepLdIqOperands.operand _ _ H R _ _ U).
Qed.
Definition values (s:nat->IFF) k p n :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 source (fst(s q)) false u=word (fst(s(S k))) 215200 /\
 source (fst(s q)) true u=word (fst(s(S k))) 215215.
Lemma data init env s k p n :
 DutTrace.legal init env s (S k) -> (p<k)%nat -> values s k p n ->
 NpcDeepLdIqStall.data s k p n.
Proof.
 intros L P V u U E I q Q. pose proof (proj1 Q) as A.
 destruct (pair init env s q u (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) U) as [X Y].
 rewrite X,Y. exact (V u U E I q Q).
Qed.
Definition supplied (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n -> values s k p n.
Lemma reduce init env s k i :
 DutTrace.legal init env s (S k) -> supplied s k i ->
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n -> NpcDeepLdIqStall.data s k p n.
Proof.
 intros L V n t m A p P C. exact (data init env s k p n L (proj2 P) (V t m A p P C)).
Qed.
End NpcDeepLdIqReads.
