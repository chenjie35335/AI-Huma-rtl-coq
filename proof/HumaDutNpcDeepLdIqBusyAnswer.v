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

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime
 HumaDutStqDataForward.

From Huma Require Import HumaDutRobDoneIndex.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqDataForward.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBWakeDemand HumaDutReadZero HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdIqBusyHistory HumaDutNpcDeepLdIqWakeAccount
 HumaDutCsrPathIqPairSource HumaDutRobDoneOrigin HumaDutStqFastTypeQBWakeIssue HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqBusyNoIssue.
Module NpcDeepLdIqBusyAnswer.
Import StqFastTypeQBWakeStart StqFastTypeQBWakeBroadcast StqFastTypeQBWakeCover
 NpcDeepLdIqBusyHistory WbRobRetained LoadLogic.
Definition request (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 fast (fst(s(S p))) v=true /\ ((S p<k)%nat -> retained s p v).
Definition prepared env (t:nat) (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 ready env s (S p) t ->
 fast (fst(s(S p))) v=true /\ ((S p<k)%nat -> retained s p v).
Definition linked env (t:nat) (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 ready env s (S p) t -> (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 fast (fst(s(S p))) v=true /\ ((S p<k)%nat -> retained s p v).
Theorem asleep_linked init env s t q k v n :
 DutTrace.legal init env s t -> covers env s t -> (0<q<k /\ k<t)%nat -> 0<v<128 ->
 ready env s q t -> owner s q v n -> owner s (S q) v n ->
 StqFastTypeQBWakeDemand.asleep (fst(s q)) v=false ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 linked env t s q v k -> fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> retained s q v).
Proof.
 intros L C T V R A B X D Req.
 destruct t as [|j];[lia|].
 destruct (source init env s j q v n L (proj1 C) ltac:(lia) V A X) as (p&P&(i&I&F&E)&Z).
 assert (O:forall r,(p<=r<=S q)%nat -> owner s r v n).
 { intros r J. destruct (Nat.eq_dec r (S q)) as [->|];[exact B|exact (proj1 (Z r ltac:(lia)))]. }
 assert (Y:ready env s (S p) (S j)).
 { intros r J. destruct (Nat.lt_ge_cases r q) as [U|U];[|apply R;lia].
   pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 (O (S r) ltac:(lia))))) as H.
   destruct (RobOrigin.back _ _ _ _ _ (prefix _ _ _ _ (S r) L ltac:(lia)) (proj1 H)) as [G [W _]]. exact (conj G W). }
 destruct (Req p n i ltac:(lia) I F E (O (S p) ltac:(lia)) ltac:(intros;apply O;lia)
    ltac:(intros;exact (proj2 (O (S(S p)) ltac:(lia)))) Y ltac:(intros;apply O;lia)) as [G W].
 assert (Pr:pressure s (S p) v (S j)).
 { intros l M H K. split;[lia|exact (W ltac:(lia) l M H K)]. }
 destruct (StqFastTypeQBWakeIssue.issue init env s (S p) v (S j) L ltac:(lia) Y Pr G) as (r&J&H&m&z&U).
 assert (Q:r=S q).
 { destruct (Nat.eq_dec r (S q));[assumption|]. exfalso.
   exact (NpcDeepLdIqBusyNoIssue.none _ _ _ _ r v n L C ltac:(lia) (proj1 (Y r ltac:(lia)))
     (O r ltac:(lia)) (proj2 (O (S r) ltac:(lia))) m z U). }
 subst r. split;[exact H|]. intro K. exfalso.
 exact (NpcDeepLdIqBusyNoIssue.none _ _ _ _ (S q) v n L C ltac:(lia) (proj1 (Y (S q) ltac:(lia))) B (D K) m z U).
Qed.
Theorem asleep_ready init env s t q k v n :
 DutTrace.legal init env s t -> covers env s t -> (0<q<k /\ k<t)%nat -> 0<v<128 ->
 ready env s q t -> owner s q v n -> owner s (S q) v n ->
 StqFastTypeQBWakeDemand.asleep (fst(s q)) v=false ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 prepared env t s q v k -> fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> retained s q v).
Proof.
 intros L C T V R A B X D Req.
 refine (asleep_linked init env s t q k v n L C T V R A B X D _).
 intros p m i P I F E G O M Y _. exact (Req p m i P I F E G O M Y).
Qed.
Theorem asleep init env s t q k v n :
 DutTrace.legal init env s t -> covers env s t -> (0<q<k /\ k<t)%nat -> 0<v<128 ->
 ready env s q t -> owner s q v n -> owner s (S q) v n ->
 StqFastTypeQBWakeDemand.asleep (fst(s q)) v=false ->
 ((S q<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S q)))) n) 0=true) ->
 request s q v k -> fast (fst(s(S q))) v=true /\ ((S q<k)%nat -> retained s q v).
Proof.
 intros L C T V R A B X D Req.
 apply (asleep_ready init env s t q k v n L C T V R A B X D).
 intros p m i P I F E G O M _. exact (Req p m i P I F E G O M).
Qed.
Theorem reduce init env s t a q k v :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat -> 0<v<128 ->
 ready env s a t -> request s q v k -> NpcDeepLdIqWakeAccount.response s a v q k.
Proof.
 intros L C T V R Req n O [[-> [A X]]|[(i&I&F&E) W]] D.
 - exact (asleep init env s t a k v n L C ltac:(lia) V R A O X D Req).
 - exact (Req q n i ltac:(lia) I F E O ltac:(lia) D).
Qed.
End NpcDeepLdIqBusyAnswer.
