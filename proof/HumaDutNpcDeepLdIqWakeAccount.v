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
 HumaDutRobDoneIndex.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqDataForward.
From Huma Require Import HumaDutStqFastTypeQBWakeWindow HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBWakePulse1 HumaDutStqFastTypeQBWakePulse2 HumaDutNpcDeepLdIqWakeRules HumaDutStqFastTypeQBWakeDemand HumaDutReadZero HumaDutBus HumaDutFrame.
Module NpcDeepLdIqWakeAccount.
Import StqFastTypeQBWakeWindow LoadLogic StqFastTypeQBWakeStart StqFastTypeQBWakeDemand.
Definition issued (s:nat->IFF) a q v n :=
 (q=a /\ owner s a v n /\
   asleep (fst(s a)) v=false) \/
 (StqFastTypeQBWakeBroadcast.event (fst(s q)) v /\ ((a<q)%nat -> owner s q v n)).
Definition response (s:nat->IFF) a v q k :=
 forall n, owner s (S q) v n -> issued s a q v n ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> StqFastTypeQBWakeCover.retained s q v).
Lemma event d st b i :
 Frame.observed d st -> (i<8)%nat ->
 flag st (ReadZero.id (pulse (NpcDeepLdIqWakeRules.entry b i)))=true ->
 StqFastTypeQBWakeBroadcast.event st (Bus.word st (NpcDeepLdIqWakeRules.source b i)).
Proof.
 intros H I. destruct b.
 - pose proof (StqFastTypeQBWakePulse2.source _ _ _ H I) as G.
   do 8 (destruct i;[exact G|]);lia.
 - pose proof (StqFastTypeQBWakePulse1.source _ _ _ H I) as G.
   do 8 (destruct i;[exact G|]);lia.
Qed.
Theorem reduce init env s a k v t q :
 DutTrace.legal init env s t -> covers env s t -> (0<a<k /\ k<t)%nat -> v<>0 ->
 ready env s a t -> quiet s (S a) t v ->
 pressure s k v t -> (a<=q<k)%nat -> (forall n,owner s (S q) v n -> issued s a q v n) -> response s a v q k -> once s k v t.
Proof.
 intros L C B NZ R Q G Y D E.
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
   pose proof (conj U (StqFastTypeQBWakeFuture.step _ _ _ _ p (S q) _ _ _ L C ltac:(lia) Z I)) as V.
   destruct (E n V (D n V) U1) as [T P1].
   assert (P:pressure s (S q) v t).
   { destruct (Nat.eq_dec (S q) k) as [->|E0];[exact G|]. intros i B0 Y0 N.
     split;[lia|exact (P1 ltac:(lia) i B0 Y0 N)]. }
   pose proof (prior init env s t a k v q L C ltac:(lia) NZ R Q T P G) as X.
   pose proof (proj1 (proj1 X p A (ex_intro _ n (ex_intro _ z I)))) as Z0. congruence.
Qed.

End NpcDeepLdIqWakeAccount.
