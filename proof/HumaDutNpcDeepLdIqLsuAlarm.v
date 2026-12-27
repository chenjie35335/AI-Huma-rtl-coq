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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutSqNextSignals.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobCommit HumaDutRobDoneHistory HumaDutSqNextUpdate
 HumaDutSqNextEntries HumaDutSqNextCollision HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutRobDonePhysical HumaDutRobFlags HumaDutPriority HumaDutEdge.
Module NpcDeepLdIqLsuAlarm.
Import WbRobRetained SqNextSignals.
Definition alarm st n:=flag st (SqNextEntries.start (n mod 8) (n/8)+7).
Lemma retained init env s a j n:
 DutTrace.legal init env s j -> (n<128)%nat -> RobHistory.continuous env s a j n ->
 forall t,(a<t<j)%nat ->
 alarm (fst(s(S t))) n=collision (fst(s t)) n || alarm (fst(s t)) n.
Proof.
 intros L N (_&A&G) t I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 pose proof (DutEdge.previous _ _ _ _ K) as E.
 destruct (Frame.at_edge _ _ _ _ E) as [d H].
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (F:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 destruct (SqNextUpdate.on_trace _ _ _ _ _ _ K B F) as [_ [Y _]].
 unfold alarm at 1. unfold flag. rewrite Y. unfold SqNextUpdate.next,SqNextUpdate.running.
 rewrite (WbRobCommit.running _ _ _ _ E (proj1 (A t ltac:(lia)))),
   (StqFastTypeLink.allocation _ _ N),(G t ltac:(lia)),(SqNextCollision.replayed _ _ _ _ H B F).
 replace (8*(n/8)+n mod 8)%nat with n by (apply Nat.div_mod;lia).
 unfold alarm. destruct (collision _ _ || _);reflexivity.
Qed.
Lemma silent init env s a j i n:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 n=RobPhysical.index (fst(s j)) i -> RobHistory.continuous env s a j n ->
 RobFlags.on (fst(s j)) i 5=false ->
 forall u,(a<u<j)%nat -> collision (fst(s u)) n=false.
Proof.
 intros L E X A F.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ P]]].
 assert (N:(n<128)%nat) by (rewrite X;exact (proj1 (P i ltac:(lia)))).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (Y:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite (proj2 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) in F.
 change ((snd (SqNextReplay.selected s j i)=?1)=false) in F. subst n. change ((snd (SqNextReplay.replay s j ((RobPhysical.index (fst (s j)) i) mod 8) ((RobPhysical.index (fst(s j)) i)/8))=?1)=false) in F. rewrite (SqNextReplay.history _ _ _ _ _ _ K B Y) in F.
 set (n:=RobPhysical.index (fst(s j)) i) in *. change (alarm (fst(s j)) n=false) in F.
 pose proof (retained _ _ _ _ _ _ K N A) as T.
 intros u I. destruct (collision (fst(s u)) n) eqn:C;[|reflexivity].
 assert (R:forall k,(u<k<=j)%nat -> alarm (fst(s k)) n=true).
 { intros k. induction k as [|k IH];intros Q;[lia|].
   rewrite (T k ltac:(lia)). destruct (Nat.eq_dec u k) as [<-|D];[rewrite C;reflexivity|].
   rewrite (IH ltac:(lia)),orb_true_r. reflexivity. }
 rewrite (R j ltac:(lia)) in F. discriminate.
Qed.
End NpcDeepLdIqLsuAlarm.
