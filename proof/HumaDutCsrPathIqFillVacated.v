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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutStateNextReusedTag.

From Huma Require Import HumaDutCsrPathIqOnceRank HumaDutRobDoneTally HumaDutStateNextPushSpan
 HumaDutStateNextDepth HumaDutCsrPathFreeHead.
From Huma Require Import HumaDutCsrPathFreeBudget HumaDutCsrPathFreeCursor HumaDutCsrPathIqRingSlot
 HumaDutCsrPathIqRingAcross HumaDutCsrPathIqRingFinish.
From Huma Require Import HumaDutCsrPathIqFillDepth HumaDutStateNextReusedTag.
Module CsrPathIqFillVacated.
Import CsrPathIqRingSlot CsrPathIqRingAcross CsrPathFreeClaim CsrPathFreeBudget CsrPathFreeCursor
 CsrPathIqFillDepth CsrPathIqOnceRank StateNextPushSpan WbRobRetained.
Definition front st i:=(cursor st+RobTally.tally (alloc st) i) mod 128.
Definition gone st a:=depth st+distance st a<128.
Definition aligned env s k:=
 forall u h p a,(0<u<k)%nat -> (h<8)%nat -> ExDivTrace.rst env u=true ->
 alloc (fst(s u)) h=true -> claim env s u h p a ->
 front (fst(s u)) h=a.
Lemma paid st h a:(h<8)%nat -> alloc st h=true -> front st h=a ->
 depth st+distance st a<128+takes st.
Proof.
 intros H E X. unfold front in X. unfold depth,distance.
 set (n:=RobTally.tally (alloc st) h) in *.
 assert (N:n<takes st).
 { pose proof (StateNextReusedTag.mono (alloc st) (S h) 8 H) as G.
   change (n+Z.b2z (alloc st h)<=takes st) in G. rewrite E in G. cbn [Z.b2z] in G. lia. }
 assert (B:0<=n) by apply RobTally.range.
 pose proof (Z.div_mod (word st 256300-cursor st) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.div_mod (cursor st+n) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (word st 256300-cursor st) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (a-word st 256300) 128 ltac:(lia)). lia.
Qed.
Lemma flush init env s q a:DutTrace.legal init env s (S q) -> ExDivTrace.rst env q=true ->
 flag (fst(s q)) 89879=true -> gone (fst(s(S q))) a -> hidden (fst(s(S q))) a.
Proof.
 intros L R X. unfold gone,hidden,depth,StateNextDepth.depth.
 rewrite (CsrPathFreeHead.step _ _ _ _ L),(CsrPathFreeCursor.step _ _ _ _ L),R.
 unfold CsrPathFreeHead.advance. rewrite X. auto.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis S0:CsrPathIqLimitReach.separated env s k.
Theorem retired u h p a:(0<u<k)%nat -> (h<8)%nat -> ExDivTrace.rst env u=true ->
 alloc (fst(s u)) h=true -> claim env s u h p a -> front (fst(s u)) h=a ->
 forall q,(u<=q<k)%nat -> stays env s a p (S q) -> gone (fst(s(S q))) a.
Proof.
 intros U H R E C D.
 destruct (CsrPathIqOnceRank.granted _ _ _ u h p a (prefix _ _ _ _ u L ltac:(lia)) (proj1 U) H E C)
   as (_&B&_).
 assert (A:0<=a<128) by (rewrite <-D;apply Z.mod_pos_bound;lia).
 induction q as [|q IH];intros Q F;[lia|].
 destruct (F (S q) ltac:(lia)) as [Ru W].
 pose proof (prefix _ _ _ _ (S(S q)) L ltac:(lia)) as Lq.
 unfold gone. rewrite (exact_step _ _ _ _ L N P S0 (S q) ltac:(lia) Ru),
   (tail_shift _ _ _ _ Lq Ru a A W).
 unfold next,gives. destruct (Nat.eq_dec u (S q)) as [->|T].
 - pose proof (paid _ _ _ H E D). lia.
 - specialize (IH ltac:(lia) ltac:(intros x X;apply F;lia)).
   unfold gone in IH. pose proof (packet (fst(s(S q)))). lia.
Qed.
Theorem sufficient:aligned env s k -> CsrPathIqRingFinish.flushed env s k.
Proof.
 intros G u h p a U H R E C q Q F X.
 exact (flush _ _ _ _ a (prefix _ _ _ _ (S q) L ltac:(lia)) (proj1 (F q
   ltac:(destruct C as (v&t&m&b&D&W&_);pose proof (proj1 W);pose proof (proj1 (proj1 D));lia))) X
   (retired _ _ _ _ U H R E C (G _ _ _ _ U H R E C) q Q F)).
Qed.
End Run.
End CsrPathIqFillVacated.
