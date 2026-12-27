From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutTrace HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqBusyBits HumaDutNpcDeepLdIqBusyClear
 HumaDutNpcDeepLdIqBusyEdge HumaDutWbRobEdge HumaDutStateNextLocal HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqBusySeed HumaDutRetire.
Module NpcDeepLdIqBusyHistory.
Import WbRobRetained StqFastTypeQBWakeStart NpcDeepLdIqBusyBits.

Definition chain (s:nat->IFF) p q v n :=
 forall r,(p<=r<=q)%nat -> owner s r v n /\
 ((r<q)%nat -> WbRobEdge.replaced (fst(s r)) n=false).
Theorem source init env s j q v n :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (0<q<=j)%nat -> 0<v<128 -> owner s q v n -> asleep (fst(s q)) v=false ->
 exists p,(0<p<q)%nat /\ StqFastTypeQBWakeBroadcast.event (fst(s p)) v /\ chain s p q v n.
Proof.
 intros L N. induction q as [|q IH];intros Q V A Y;[lia|].
 pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as L1.
 pose proof (StateNextLocal.nonzero_running _ _ _ _ _ L1 (proj1 (proj1 A))) as R.
 assert (Pos:(0<q)%nat).
 { destruct q;[|lia]. destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_). discriminate (Retire.unique _ _ _ _ _ R Z). }
 rewrite (NpcDeepLdIqBusyEdge.step _ _ _ _ _ L1 R V) in Y.
 apply orb_false_iff in Y as [Off K].
 assert (Hold:WbRobEdge.replaced (fst(s q)) n=false).
 { apply not_true_iff_false. intro D. rewrite (NpcDeepLdIqBusySeed.set_busy _ _ _ _ _ _ L1 A V D) in Off. discriminate. }
 pose proof (earlier init env s j q v n L N ltac:(lia) A Hold) as B.
 destruct (freed (fst(s q)) v) eqn:F.
 - exists q. split;[lia|]. split.
   + destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L1)) as [d H].
     exact (NpcDeepLdIqBusyClear.source _ _ _ H V F).
   + intros r J. destruct (Nat.eq_dec r q) as [->|Z];[auto|]. replace r with (S q) by lia. split;[exact A|intros;lia].
 - change (asleep (fst(s q)) v && true=false) in K. rewrite andb_true_r in K.
   destruct (IH ltac:(lia) V B K) as (p&P&E&C).
   exists p. split;[lia|]. split;[exact E|].
   intros r J. destruct (Nat.eq_dec r (S q)) as [->|Z];[split;[exact A|intros;lia]|].
   destruct (C r ltac:(lia)) as [U W]. split;[exact U|].
   destruct (Nat.eq_dec r q) as [->|];auto;intros;apply W;lia.
Qed.
End NpcDeepLdIqBusyHistory.
