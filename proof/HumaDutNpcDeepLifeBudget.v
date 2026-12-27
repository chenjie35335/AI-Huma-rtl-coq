From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
Module NpcDeepLifeBudget.
Import RobRecover RobOccupancy WbRobRetained NpcDeepLifeWindow RobEnqueue.
(* Number of committed rows, with the full-flush case ruled out by running. *)
Fixpoint consumed (s:nat->IFF) t k := match k with
| O=>0 | S q=>if Nat.leb t q then consumed s t q+used (fst(s q)) else 0 end.
(* Count relative to the dispatch tail at t. Rollbacks may retract the tail. *)
Definition delta (s:nat->IFF) t k :=
 consumed s t k + Done.count (fst(s k)) - Done.count (fst(s t)).
Lemma start s t : consumed s t t=0.
Proof. destruct t;[reflexivity|]. cbn [consumed]. rewrite (proj2 (Nat.leb_gt (S t) t) ltac:(lia)). reflexivity. Qed.
Lemma advance init env s t k :
 DutTrace.legal init env s k -> (t<=k)%nat ->
 (forall q,(t<=q<k)%nat -> running env s q) ->
 forall x, RobProgress.address (fst(s k)) x =
 RobProgress.address (fst(s t)) (consumed s t k+x).
Proof.
 induction k as [|k IH];intros L T R x.
 - assert (t=0%nat) by lia. subst. rewrite start,Z.add_0_l. reflexivity.
 - destruct (Nat.eq_dec t (S k)) as [->|E];[rewrite start,Z.add_0_l;reflexivity|].
   destruct (next _ _ _ _ L (R k ltac:(lia))) as (_ & _ & M & _).
   rewrite (RobOrigin.move _ _ _ M),(IH (DutEdge.previous _ _ _ _ L) ltac:(lia) ltac:(intros;apply R;lia)).
   cbn [consumed]. rewrite (proj2 (Nat.leb_le t k) ltac:(lia)),Z.add_assoc. reflexivity.
Qed.
Definition bounded (s:nat->IFF) t k r :=
 forall q,(t<q<=k)%nat -> 0<incoming (fst(s q)) ->
 r<delta s t q /\ delta s t q+incoming (fst(s q))<=128+r.
Theorem protect init env s t k n r :
 DutTrace.legal init env s (S k) -> (n<128)%nat ->
 target (fst(s t)) r=Z.of_nat n ->
 (forall q,(t<=q<k)%nat -> running env s q) ->
 bounded s t k r -> unallocated s (S t) (S k) n.
Proof.
 intros L N X R B q Q. destruct (WbRobEdge.replaced (fst(s q)) n) eqn:Y;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [d H].
 destruct (proj1 (RobRetention.interval _ _ n H N) Y) as (x & I & T).
 specialize (B q ltac:(lia) ltac:(lia)).
 unfold target in X,T.
 rewrite (advance init env s t q (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) ltac:(lia) ltac:(intros;apply R;lia)) in T.
 unfold RobProgress.address in T,X. unfold delta in B.
 pose proof (Z.div_mod (RobCursor.head (fst(s t)) + (Done.count (fst(s t))+r)) 128 ltac:(lia)).
 pose proof (Z.div_mod (RobCursor.head (fst(s t)) + (consumed s t q + (Done.count (fst(s q))+x))) 128 ltac:(lia)).
 lia.
Qed.
End NpcDeepLifeBudget.
