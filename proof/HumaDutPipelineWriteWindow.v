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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutExLoadMux HumaDutLdOwnerRead.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteState HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdArmed HumaDutNpcDeepLdArrival HumaDutNpcDeepLdIqLsuSpan HumaDutNpcDeepLdBound
 HumaDutNpcDeepLdFlow HumaDutCsrPathIqLoadPending HumaDutStqFastTypeQPlain HumaDutLdOwnerUpdate
 HumaDutExLoadMux HumaDutWbRobRetained.
Import NpcDeepLdState NpcDeepLdKeep PipelineWriteState PipelineWriteDc.
Module PipelineWriteWindow.
Definition interrupt st q:=returned st q=true \/ LdOwnerUpdate.allocated st q=true.
Section Steps.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma waiting k q: (0<k<h)%nat -> 0<=q<64 -> selected (fst(s k)) q ->
 ~interrupt (fst(s k)) q ->
 NpcDeepLdFlush.value_in (fst(s k)) q=if NpcDeepLdFlush.killed (fst(s k)) q then 0 else 3.
Proof.
 intros K Q A B.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as [d [H R]].
 assert (U:returned (fst(s k)) q=false) by (destruct (returned _ _) eqn:E;[exfalso;apply B;left;exact E|reflexivity]).
 assert (D:LdOwnerUpdate.allocated (fst(s k)) q=false) by
   (destruct (LdOwnerUpdate.allocated _ _) eqn:D;[exfalso;apply B;right;exact D|reflexivity]).
 assert (X:2<=state (fst(s k)) q<=3) by (destruct A as [A|[A _]];lia).
 assert (W:ExLoadAgUpdate.accepted (fst(s k)) q=false).
 { destruct (ExLoadAgUpdate.accepted _ _) eqn:T;[|reflexivity].
   pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q ltac:(lia) T) as F.
   pose proof (NpcDeepLdArrival.launch _ _ _ _ L (proj1 (NpcDeepLdIqLsuSpan.launches _ _ _ _ L N)) _ K _ Q F) as Y.
   pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q Y). lia. }
 destruct (PipelineWriteState.early _ _ _ H R Q A U) as [B0 B1]. rewrite W in B1.
 unfold NpcDeepLdFlush.value_in.
 destruct (NpcDeepLdFlush.replay _ _) eqn:Z.
 { pose proof (proj1 (NpcDeepLdFlush.replayed _ _ H _ Q Z)) as Z0. unfold state in X. lia. }
 destruct (NpcDeepLdFlush.alive_reset _ _ H _ Q) as [_ [_ Z0]].
 rewrite Z0,B0,D,B1. reflexivity.
Qed.
Lemma protect k q: (0<k<h)%nat -> 0<=q<64 -> selected (fst(s k)) q ->
 ~interrupt (fst(s k)) q -> busy (fst(s (S k))) q=true -> state (fst(s(S k))) q=3.
Proof.
 intros K Q A B V.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as J.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ J)) as [d H].
 pose proof (proj2 (step _ _ _ _ _ J Q V)) as Y.
 change (word (fst(s(S k))) (LdOwnerRead.ff q 24)=word (fst(s k)) (ReadZero.id (NpcDeepLdGate.incoming q))) in Y.
 rewrite (NpcDeepLdFlush.forward _ _ H _ Q),(waiting k q K Q A B) in Y.
 destruct (NpcDeepLdFlush.killed _ _).
 - unfold busy in V. rewrite Y in V. discriminate V.
 - exact Y.
Qed.
Lemma walk k p q: (0<k<=p /\ p<=h)%nat -> 0<=q<64 -> selected (fst(s k)) q ->
 busy (fst(s p)) q=true ->
 (exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q) \/ (selected (fst(s p)) q /\ ((k<p)%nat -> state (fst(s p)) q=3)).
Proof.
 induction p as [|p IH];[lia|].
 intros J Q F G. destruct (Nat.eq_dec k (S p)) as [E|E];[subst k;right;split;[exact F|lia]|].
 destruct (returned (fst(s p)) q) eqn:R.
 { left. exists p. split;[lia|left;exact R]. }
 destruct (LdOwnerUpdate.allocated (fst(s p)) q) eqn:A.
 { left. exists p. split;[lia|right;exact A]. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 pose proof (NpcDeepLdFlow.keeps _ _ _ _ _ P Q
  (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N p ltac:(lia) q Q))
  (NpcDeepLdBound.response _ _ H _ Q) G A) as V.
 destruct (IH ltac:(lia) Q F V) as [(t&T&X)|[S0 _]].
 - left;exists t;split;[lia|exact X].
 - pose proof (protect p q ltac:(lia) Q S0 ltac:(unfold interrupt;rewrite R,A;intros [D|D];discriminate D) G) as B.
   right. split;[left;exact B|intros;exact B].
Qed.
Theorem crossing k p q:
 (0<k<p /\ p<=h)%nat -> 0<=q<64 -> state (fst(s k)) q=2 -> command (fst(s k)) q ->
 state (fst(s p)) q=2 -> exists t,(k<=t<p)%nat /\ interrupt (fst(s t)) q.
Proof.
 intros J Q F C G.
 assert (V:busy (fst(s p)) q=true) by (unfold busy;unfold state in G;rewrite G;reflexivity).
 destruct (walk k p q ltac:(lia) Q (or_intror (conj F C)) V) as [A|[_ A]];[exact A|].
 specialize (A ltac:(lia)). lia.
Qed.
End Steps.
End PipelineWriteWindow.
