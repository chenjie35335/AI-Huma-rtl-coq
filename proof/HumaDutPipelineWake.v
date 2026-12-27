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
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBWakeFuture.
Import StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime StqDataForward.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutFrame.
From Huma Require Import HumaDutNpcDeepLdIqBusyBits HumaDutNpcDeepLdIqBusyClear
 HumaDutNpcDeepLdIqBusySeed HumaDutNpcDeepLdIqBusyEdge HumaDutNpcDeepLdIqWakeAccount
 HumaDutWbRobRetained HumaDutPipelineJoint HumaDutEdge.
Module PipelineWake.
Import StqFastTypeQBWakeStart NpcDeepLdIqBusyBits NpcDeepLdIqWakeAccount WbRobRetained.

(* Trace the busy bit only as far back as the consumer's allocation.
   If the bit is already clear there, a pending producer cannot be new. *)
Lemma trace init env s t a k v :
 DutTrace.legal init env s t -> covers env s t ->
 (0<a<k /\ k<t)%nat -> 0<v<128 -> ready env s a t ->
 asleep (fst(s k)) v=false ->
 exists q,(a<=q<k)%nat /\ forall n,owner s (S q) v n -> issued s a q v n.
Proof.
 intros L C B V R. induction k as [|k IH];[lia|]. intro Y.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as K.
 rewrite (NpcDeepLdIqBusyEdge.step _ _ _ _ _ K (proj1 (R k ltac:(lia))) V) in Y.
 apply orb_false_iff in Y as [Off Y].
 assert (Old:forall n, owner s (S k) v n -> owner s k v n).
 { intros n O. apply (earlier init env s (Nat.pred t) k v n (prefix _ _ _ _ (S (Nat.pred t)) L ltac:(lia))).
   - exact (PipelineJoint.plain s t (S (Nat.pred t)) (proj1 C) ltac:(lia)).
   - lia.
   - exact O.
   - apply not_true_iff_false. intro H.
     rewrite (NpcDeepLdIqBusySeed.set_busy _ _ _ _ _ _ K O V H) in Off. discriminate. }
 destruct (freed (fst(s k)) v) eqn:F.
 - exists k. split;[lia|]. intros n O. right. split;[|intros;exact (Old n O)].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d H].
   exact (NpcDeepLdIqBusyClear.source _ _ _ H V F).
 - change (asleep (fst(s k)) v && true=false) in Y. rewrite andb_true_r in Y.
   destruct (Nat.eq_dec k a) as [->|D].
   + exists a. split;[lia|]. intros n O. left. exact (conj eq_refl (conj (Old n O) Y)).
   + destruct (IH ltac:(lia) Y) as (q&Q&I). exists q. split;[lia|exact I].
Qed.

Definition sample (s:nat->IFF) a k v :=
 forall n, owner s k v n ->
 fast (fst(s k)) v=true \/
 (asleep (fst(s k)) v=false /\
  forall q,(a<=q<k)%nat -> response s a v q k).

Theorem once_at init env s t a k v :
 DutTrace.legal init env s t -> covers env s t ->
 (0<a<k /\ k<t)%nat -> 0<v<128 -> ready env s a t ->
 quiet s (S a) t v -> pressure s k v t -> sample s a k v -> once s k v t.
Proof.
 intros L C B V R Q G D.
 destruct (fast (fst(s k)) v) eqn:F.
 - apply (StqFastTypeQBHeldSeedOnce.reduce init env s k v t L C ltac:(lia) ltac:(lia)
      (proj1 (R (Nat.pred k) ltac:(lia))) ltac:(intros p A;apply R;lia) G ltac:(intros p A;apply Q;lia)).
   intros n U0;exact F.
 - split;[|congruence]. intros p A (n&z&I).
   pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p n v z L C ltac:(lia) ltac:(lia)
     (CsrPathIqLoadMatch.memory init env s t p v L (proj1 C) (proj2 A) ltac:(lia)) I) as H.
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L (proj1 C) (proj1 (proj2 C)))) as Dr.
   destruct (StqFastTypeQBHeldOnceEdge.history _ _ _ _ k p _ _ L Dr A ltac:(intros u T;apply Q;lia) H)
    as [U Z].
   pose proof (StqFastTypeQBWakeFuture.step _ _ _ _ p k _ _ _ L C A Z I) as Pen.
   destruct (D n (conj U Pen)) as [X|[Y E]];[congruence|].
   destruct (trace _ _ _ _ _ _ _ L C B V R Y) as (q&T&J).
   pose proof (NpcDeepLdIqWakeAccount.reduce init env s a k v t q L C B ltac:(lia) R Q G T J (E q T)) as X.
   pose proof (proj1 (proj1 X p A (ex_intro _ n (ex_intro _ z I)))) as Z0. congruence.
Qed.
End PipelineWake.
