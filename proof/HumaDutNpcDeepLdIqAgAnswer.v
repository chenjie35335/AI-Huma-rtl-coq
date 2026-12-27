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

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward.

From Huma Require Import HumaDutRobDoneIndex.
Import StqFastTypeQBHeldTime StqDataForward.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBWakeBroadcast HumaDutReadZero HumaDutBus.

From Huma Require Import HumaDutNpcDeepLdIqWakeAccount HumaDutCsrPathIqPairSource
 HumaDutRobDoneOrigin HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqBusyAnswer.
From Huma Require Import HumaDutStqFastTypeQBWakeAnswer HumaDutNpcDeepLdIqAgLock
 HumaDutNpcDeepLdIqAgPressure.
From Huma Require Import HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake
 HumaDutNpcDeepLdIqLsuOwner.
From Huma Require Import HumaDutStateNextLocal.
Module NpcDeepLdIqAgAnswer.
Import StqFastTypeQBWakeStart StqFastTypeQBWakeBroadcast StqFastTypeQBWakeCover WbRobRetained
 LoadLogic.
Definition promise (s:nat->IFF) p i v k n :=
 (~ StqFastTypeQBWakeAnswer.handled s p i n v ->
   ((14<=i<18)%nat -> flag (fst(s p)) (NpcDeepLdIqLsuPins.hold i)=true) ->
   NpcDeepLdIqAgPressure.hit_port (fst(s(S p))) v) /\
 ((S p<k)%nat -> NpcDeepLdIqAgLock.hold s (S p) v).
Definition request (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 promise s p i v k n.
Definition stripped (s:nat->IFF) q v k :=
 forall p n i,(0<p<=q)%nat -> (i<18)%nat ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> ((p<q)%nat -> owner s p v n) ->
 ((S p<k)%nat -> Z.testbit (RobIndex.phy_pending (fst(s(S(S p)))) n) 0=true) ->
 (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 ~StqFastTypeQBWakeAnswer.handled s p i n v -> (i<4 \/ 14<=i)%nat ->
 ((14<=i<18)%nat -> flag (fst(s p)) (NpcDeepLdIqLsuPins.hold i)=true) ->
 NpcDeepLdIqAgPressure.hit_port (fst(s(S p))) v.
Definition held (s:nat->IFF) q v k :=
 forall p n,(0<p<=q)%nat -> (forall y,(p<y<=S q)%nat -> owner s y v n) ->
 (S p<k)%nat -> NpcDeepLdIqAgLock.hold s (S p) v.
Lemma discharge s q v k :
 (forall n,owner s (S q) v n -> StateNextLocal.in_window (fst(s(S(S q)))) n) ->
 held s q v k -> stripped s q v k -> request s q v k.
Proof.
 intros W H A p n i P I F E G O D Y. split;[|exact (H p n P Y)].
 intros Neg. refine (A p n i P I F E G O D Y Neg _).
 assert (InW:StateNextLocal.in_window (fst(s(S(S p)))) n).
 { destruct (Nat.eq_dec p q) as [->|];[exact (W n G)|].
   exact (proj1 (proj2 (proj1 (proj1 (proj1 (Y (S(S p)) ltac:(lia))))))). }
 destruct (lt_dec i 4),(lt_dec i 14);try lia.
 exfalso. apply Neg. destruct (lt_dec i 6).
 - right;right;split;[lia|left;exact InW].
 - destruct (lt_dec i 8).
   + right;left;split;[lia|left;exact InW].
   + left;right;split;[lia|exact InW].
Qed.
Lemma port init env s t p i v k n :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> v<>0 ->
 ready env s (S p) t ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> promise s p i v k n ->
 NpcDeepLdIqAgPressure.hit_port (fst(s(S p))) v.
Proof.
 intros L C T NZ R F E A [H G].
 destruct (StqFastTypeQBWakeAnswer.choose s p i n v) as [D|D].
   - exact (StqFastTypeQBWakeAnswer.hit_port init env s t p n i v L C ltac:(lia) R F E A D).
   - apply H;[exact D|]. intro I.
     destruct (NpcDeepLdIqLsuPins.elements _ I) as (r&c&e&J&W).
     pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 A))) as Y.
     destruct (RobOrigin.back _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) (proj1 Y)) as [G0 _].
     rewrite <- (proj1 W).
     exact (NpcDeepLdIqLsuOwner.deferred _ _ _ _ p v n c e L (proj1 C) ltac:(lia)
       (proj1 (R (S p) ltac:(lia))) A J
       (NpcDeepLdIqLsuWake.hit _ _ _ p _ _ _ _ i (prefix _ _ _ _ p L ltac:(lia)) G0 NZ J W F E)).
Qed.
Lemma promised init env s t p i v k n :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> v<>0 ->
 ready env s (S p) t ->
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true ->
 Bus.pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> promise s p i v k n ->
 fast (fst(s(S p))) v=true /\ ((S p<k)%nat -> retained s p v).
Proof.
 intros L C T NZ R F E A X.
 pose proof (port init env s t p i v k n L C T NZ R F E A X) as B.
 pose proof (proj2 X) as G.
 split;[exact (NpcDeepLdIqAgLock.hit _ _ B)|].
 intro P. exact (NpcDeepLdIqAgLock.retained init env s t p v L (proj1 C) ltac:(lia) NZ R (G P) B).
Qed.
Theorem reduce init env s t a q k v :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=q /\ q<k<t)%nat -> 0<v<128 ->
 ready env s a t -> request s q v k -> NpcDeepLdIqWakeAccount.response s a v q k.
Proof.
 intros L C T V R Req n O [[-> [A X]]|[(i&I&F&E) W]] D.
 - apply (NpcDeepLdIqBusyAnswer.asleep_linked init env s t a k v n L C ltac:(lia) V R A O X D).
   intros p m i P I F E G W M Y U.
   exact (promised init env s t p i v k m L C ltac:(lia) ltac:(lia) Y F E G (Req p m i P I F E G W M U)).
 - exact (promised init env s t q i v k n L C ltac:(lia) ltac:(lia) ltac:(intros b T0;apply R;lia) F E O
    (Req q n i ltac:(lia) I F E O ltac:(lia) D ltac:(intros y T0;replace y with (S q) by lia;exact O))).
Qed.
End NpcDeepLdIqAgAnswer.
