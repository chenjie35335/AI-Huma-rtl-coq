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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDoneCursor.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutMatchDecodeBus HumaDutWbRobEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneProgress.

From Huma Require Import HumaDutRobDoneCapacity.

From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneOccupancy.

From Huma Require Import HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy.

From Huma Require Import HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDoneHistory
 HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutRobDoneProgress.

From Huma Require Import HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBBirth HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneProgress HumaDutRobDoneHistory HumaDutRobDoneSpan.
Module StqFastTypeQBSingleExit.

Import NpcDeepLifeWindow WbRobRetained.
Definition retired env (s:nat->IFF) q n a k :=
 exists h,Priority.event (env q) (env (S q)) (fst(s q)) h /\ RobPhysical.index (fst(s q)) h=n /\
 flag (fst(s q)) 89879=false /\ StqFastTypeQBBirth.branch env s q n a k.
Lemma path start env s a u k n :
 DutTrace.legal start env s u -> (a<u)%nat -> (n<128)%nat -> WbRobEnqueue.targets (fst(s a)) n k ->
 (forall q,(a<=q<u)%nat -> running env s q) -> MatchDecodeBus.powered (env u)=true ->
 (forall q,(a<q<u)%nat -> unallocated s (S a) q n -> NpcDeepLifeWait.survives (fst(s q)) n) ->
 (exists q,(a<q<u)%nat /\ retired env s q n a k) \/ RobHistory.continuous env s a u n.
Proof.
 induction u as [|u IH];intros L A N T R P G;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O. destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (R u ltac:(lia)) as B. pose proof (NpcDeepLifeWait.power _ _ _ _ O (proj1 B)) as V.
 destruct (Nat.eq_dec a u) as [->|E].
 - right. split;[lia|]. split.
   + intros x X. replace x with u by lia. split;[exact V|]. split;[exact (proj2 B)|].
     split;[exact N|]. exact (inserted _ _ _ _ _ L B N (proj1 (WbRobEnqueue.selected _ _ _ _ H N T))).
   + intros x X;lia.
 - destruct (IH O ltac:(lia) N T ltac:(intros;apply R;lia) (proj1 B) ltac:(intros q Q;apply G;lia)) as [(q&Q&U)|C].
   { left. exists q. split;[lia|exact U]. }
   pose proof (G u ltac:(lia) (proj2 (proj2 C))) as S0.
   assert (Y:retired env s u n a k \/ holds (fst(s u)) n).
   { destruct (flag (fst(s u)) 57664) eqn:F.
     { right. intros x X D. rewrite F. exact (S0 F x X D). }
     destruct (Z_lt_ge_dec (0) (RobOccupancy.used (fst(s u)))) as [U|U].
     2:{ right. intros x X D. rewrite F;lia. }
     destruct (proj2 (proj2 (proj2 (proj1 (proj2 C) (u-1)%nat ltac:(lia))))) as [x [X D]].
     replace (S (u-1)) with u in X,D by lia.
     destruct (Z_lt_ge_dec x (RobOccupancy.used (fst(s u)))) as [J|J].
     + left. exists (Z.to_nat x). split.
       * split;[exact (NpcDeepLifeWait.power _ _ _ _ L P)|]. split;[exact V|].
         apply (proj2 (proj2 (RobSpan.spec d _ H) _)). unfold RobOccupancy.used in J. lia.
       * split;[apply Nat2Z.inj;rewrite RobProgress.index,Z2Nat.id by lia;exact D|].
         exact (conj (proj2 B) (conj C T)).
     + right. intros y W Y. rewrite F.
       pose proof (proj1 (proj2 (next _ _ _ _ L B))) as Z.
       unfold RobProgress.address in D,Y. unfold RobCapacity.bounded in Z.
       pose proof (Z.div_mod (RobCursor.head (fst(s u))+x) 128 ltac:(lia)).
       pose proof (Z.div_mod (RobCursor.head (fst(s u))+y) 128 ltac:(lia)). lia. }
   destruct Y as [Y|Y];[left;exists u;split;[lia|exact Y]|right].
   pose proof (proj2 (proj2 (proj2 (proj1 (proj2 C) (u-1)%nat ltac:(lia))))) as Live.
   replace (S (u-1)) with u in Live by lia.
   exact (RobHistory.extend _ _ _ _ _ C V (proj2 B)
      (conj N (advance _ _ _ _ _ L B Live Y)) (occupied _ _ _ _ _ L ltac:(lia) Live N)).
Qed.
End StqFastTypeQBSingleExit.
