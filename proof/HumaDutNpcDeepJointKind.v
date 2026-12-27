From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcNextLife HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobEnqueue HumaDutWbRobEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutNpcDeepLifeGiven.

From Huma Require Import HumaDutNpcDeepLifeAllocate HumaDutNpcNextDispatch.

From Huma Require Import HumaDutNpcDeepJointSilent HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutWbRobOrigin HumaDutMatchMux.
Module NpcDeepJointKind.
Import NpcDeepJointSilent NpcDeepLifeWindow NpcNextDispatch WbRobRetained.
Lemma allocate init env s t n m :
 DutTrace.legal init env s (S t) -> (n<128)%nat ->
 running env s t -> WbRobEnqueue.targets (fst(s t)) n m ->
 NpcDeepLifeGiven.branch (fst(s t)) m ->
 branch (fst(s(S t))) n.
Proof.
 intros L N R V E. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [Z C].
 apply exact_type.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
 change (ty (fst(s(S t))) n = SqNextUpdate.next (fst(s t)) (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty (fst(s t)) n mod 32)) in Y.
 rewrite Y. unfold SqNextUpdate.next.
 rewrite (NpcDeepLifeAllocate.enabled _ _ _ _ P R),(NpcNextLife.fire _ _ N),Z,(proj1 (SqNextDispatch.decoded _ _ _ _ H B I)).
 unfold SqNextDispatch.packet_kind. unfold WbRobOrigin.choice in C.
 change (MatchMux.chosen (fst(s t)) (SqNextDispatch.bank (n mod 8))=Some (WbRobEnqueue.lane m)) in C.
 rewrite C. exact E.
Qed.
Lemma held init env s q n :
 DutTrace.legal init env s (S q) -> (n<128)%nat -> running env s q ->
 WbRobEdge.replaced (fst(s q)) n=false ->
 ty (fst(s(S q))) n=ty (fst(s q)) n mod 32.
Proof.
 intros L N R A.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
 change (ty (fst(s(S q))) n = SqNextUpdate.next (fst(s q)) (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty (fst(s q)) n mod 32)) in Y.
 rewrite Y. unfold SqNextUpdate.next.
 rewrite (NpcDeepLifeAllocate.enabled _ _ _ _ (DutEdge.previous _ _ _ _ L) R),(NpcNextLife.fire _ _ N),A. reflexivity.
Qed.
Lemma retained init env s t q n m :
 DutTrace.legal init env s q -> (t<q)%nat -> (n<128)%nat ->
 WbRobEnqueue.targets (fst(s t)) n m -> NpcDeepLifeGiven.branch (fst(s t)) m ->
 (forall p,(t<=p<q)%nat -> running env s p) ->
 unallocated s (S t) q n -> branch (fst(s q)) n.
Proof.
 induction q as [|q IH];intros L T N V E R U;[lia|].
 destruct (Nat.eq_dec t q) as [->|J];[exact (allocate _ _ _ _ _ _ L N (R q ltac:(lia)) V E)|].
 pose proof (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) N V E ltac:(intros;apply R;lia) ltac:(intros x B;apply U;lia)) as A.
 unfold branch. rewrite (held _ _ _ _ _ L N (R q ltac:(lia)) (U q ltac:(lia))).
 destruct A as [-> | [-> | ->]];cbn;auto.
Qed.
End NpcDeepJointKind.
