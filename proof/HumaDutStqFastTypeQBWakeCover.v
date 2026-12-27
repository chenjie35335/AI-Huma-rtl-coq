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
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutNpcDeepTagUnited
 HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime HumaDutStqDataForward.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBWakeFuture
 HumaDutRobDoneIndex HumaDutStqFastTypeQBWakeLaunch HumaDutStqFastTypeQBWakeBus
 HumaDutStqFastTypeQBWakeCompact.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqDataForward.
From Huma Require Import HumaDutStqFastTypeQBWakeWindow HumaDutStqFastTypeQBDTag HumaDutLoadCore.
From Huma Require Import HumaDutStqFastTypeQBHeldLocked HumaDutStqFastGate HumaDutStqFastTypeQBFwdRoute HumaDutStqDataMerge.
Module StqFastTypeQBWakeCover.
Import StqFastTypeQBWakeWindow LoadLogic.
Definition signalled (s:nat->IFF) a b q v :=
 (q=a /\ flag (fst(s a)) (StqFastTypeQBWakeCompact.busy b)=false) \/
 StqFastTypeQBWakeBus.awakened (fst(s q)) v=true.
Definition retained (s:nat->IFF) q v :=
 forall i,(4<=i<27)%nat -> StqDataMerge.hit (fst(s(S q))) v (StqFastGate.feed i)=true ->
 ~StqFastTypeQBFwdRoute.priority (fst(s(S q))) i -> StqFastTypeQBHeldLocked.carried (fst(s(S(S q)))) i.
Definition response (s:nat->IFF) a b v q k :=
 forall n,has (fst(s(S q))) v n -> Z.testbit (RobIndex.phy_pending (fst(s(S q))) n) 0=true ->
 signalled s a b q v ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> retained s q v).
Definition launch (s:nat->IFF) a b k v :=
 exists q,(a<=q<k)%nat /\ signalled s a b q v /\ response s a b v q k.
Theorem reduce init env s a b k v t :
 DutTrace.legal init env s t -> covers env s t -> (0<a<k /\ k<t)%nat -> v<>0 ->
 ready env s a t -> quiet s (S a) t v ->
 pressure s k v t -> launch s a b k v -> once s k v t.
Proof.
 intros L C B NZ R Q G (q&Y&D&E).
 destruct (fast (fst(s k)) v) eqn:F.
 - apply (StqFastTypeQBHeldSeedOnce.reduce init env s k v t L C ltac:(lia) NZ
      (proj1 (R (Nat.pred k) ltac:(lia))) ltac:(intros p A;apply R;lia) G ltac:(intros p A;apply Q;lia)).
   intros n U0;exact F.
 - split;[|congruence]. intros p A (n&z&I).
   pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p _ _ _ L C ltac:(lia) NZ
     (CsrPathIqLoadMatch.memory init env s t p v L (proj1 C) (proj2 A) NZ) I) as H.
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L (proj1 C) (proj1 (proj2 C)))) as Dr.
   destruct (StqFastTypeQBHeldOnceEdge.history _ _ _ _ (S q) p _ _ L Dr ltac:(lia) ltac:(intros u T;apply Q;lia) H)
    as [U Z].
   assert (U1:(S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true).
   { intro D1. exact (StqFastTypeQBWakeFuture.step _ _ _ _ p (S(S q)) _ _ _ L C ltac:(lia) ltac:(intros m V;apply Z;lia) I). }
   destruct (E n U (StqFastTypeQBWakeFuture.step _ _ _ _ p (S q) _ _ _ L C ltac:(lia) Z I) D U1) as [T P1].
   assert (P:pressure s (S q) v t).
   { destruct (Nat.eq_dec (S q) k) as [->|E0];[exact G|]. intros i B0 Y0 N.
     split;[lia|exact (P1 ltac:(lia) i B0 Y0 N)]. }
   pose proof (prior init env s t a k v q L C ltac:(lia) NZ R Q T P G) as X.
   pose proof (proj1 (proj1 X p A (ex_intro _ n (ex_intro _ z I)))) as Z0. congruence.
Qed.
Theorem event s a b k v :
 StqFastTypeQBDTag.tag s a b=v -> StqFastTypeQBWakeLaunch.accepted s a b k -> (a<k)%nat ->
 (forall q,(a<=q<k)%nat -> response s a b v q k) -> launch s a b k v.
Proof.
 intros <- [D|(q&U&D)] T H.
 - exists a. split;[lia|]. split;[left;auto|apply H;lia].
 - exists q. split;[lia|]. split;[right;exact D|apply H;lia].
Qed.
End StqFastTypeQBWakeCover.
