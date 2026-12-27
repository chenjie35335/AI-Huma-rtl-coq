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
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutRobDoneExecute HumaDutWbRobRetained HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepPickAssignment HumaDutNpcDeepFlow.
From Huma Require Import HumaDutNpcDeepPickUnique HumaDutNpcDeepPickCapacity
 HumaDutNpcDeepPickCircuit HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutNpcDeepEpochOnce HumaDutNpcDeepEpochPut HumaDutNpcDeepPickRequest.
From Huma Require Import HumaDutMatchDispatch.
Module NpcDeepEpochUnique.
Import WbRobRetained NpcDeepPickAssignment.
Lemma fire d st m : observed d st -> (m<8)%nat -> NpcDeepLifeGiven.branch st m ->
 StqWrite.flag_of st (NpcDeepPickRequest.fire m)=true.
Proof.
 intros H M A. rewrite (NpcDeepPickCircuit.requested _ _ _ H M).
 set (p:=MatchDispatch.f21 (WbRobEnqueue.lane m)).
 assert (T:proper 5 p /\ NpcDeepFlow.rb NpcDeepFlow.Kind st m=StqWrite.cut (pick st 5 p) 0 5).
 { unfold p. do 8 (destruct m;[split;[vm_compute;auto|reflexivity]|]);lia. }
 rewrite (proj2 T),StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (good_tap d st H 5 p ltac:(lia) (proj1 T)))) by lia.
 exact A.
Qed.
Theorem single init env s n t m k l q b :
 DutTrace.legal init env s k -> (q<k)%nat -> flag (fst(s q)) (RobExecute.issued b)=true ->
 WbRobEnqueue.targets (fst(s(S t))) n m ->
 NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 path s t m k l -> path s t m q b -> False.
Proof.
 intros L Q E [V _] A (i&B&W&Y) (u&C&Z&X).
 pose proof (proj1 B) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (NpcDeepPickCapacity.fits _ _ H _ V (fire _ _ _ H (proj1 V) A)) as J.
 pose proof (NpcDeepEpochPut.unique _ _ _ _ _ H J (proj1 (proj2 B)) (proj1 (proj2 C)) W Z) as R.
 subst u. exact (NpcDeepEpochOnce.once _ _ _ _ _ l _ q b L B Y (conj (proj1 C) Q) E X).
Qed.
Definition owned s n q b :=
 exists u v, NpcDeepPickUnique.allocated s (S q) n u v /\ path s u v q b.
Lemma exclude init env s n t m k l q b :
 DutTrace.legal init env s k -> (n<128)%nat -> (S t<=q<k)%nat ->
 WbRobEnqueue.targets (fst(s(S t))) n m ->
 NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 path s t m k l -> unallocated s (S(S t)) (S q) n ->
 flag (fst(s q)) (RobExecute.issued b)=true ->
 owned s n q b -> False.
Proof.
 intros L N Q V A P U E (u&v&D&Y).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N V) as [X C].
 assert (W:NpcDeepPickUnique.allocated s (S q) n t m).
 { split;[|exact (proj1 (proj1 V))]. split;[|exact C].
   split;[lia|exact (conj X U)]. }
 destruct (NpcDeepPickUnique.unique _ _ _ _ _ _ _ D W) as [-> ->].
 exact (single _ _ _ _ _ _ _ _ _ _ L (proj2 Q) E V A P Y).
Qed.
End NpcDeepEpochUnique.
