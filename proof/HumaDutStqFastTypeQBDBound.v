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

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink.
From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQGrant
 HumaDutStqFastTypeQAddress HumaDutStqFastTypeQCursor HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQRank.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQCursor.

From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQLink.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue HumaDutStqStaFields
 HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutStqFastTypeQBPayloadStd.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDAccepted
 HumaDutStqFastTypeQBStdCause HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQBDCompact.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBPayloadStd.
From Huma Require Import HumaDutStqFastTypeQBDTags.

From Huma Require Import HumaDutStqFastTypeQBDPort HumaDutStqFastTypeQBDOnce
 HumaDutStqFastTypeQBStdDispatch HumaDutStqFastTypeQAddress HumaDutStqFastTypeQCursor
 HumaDutStqFastTypeQGrant.
Module StqFastTypeQBDBound.

Import StqFastTypeQBDHistory StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadStd
 StqFastTypeQLink StqFastTypeQIssue.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma issue d st n i : observed d st -> (i<8)%nat -> StqFastTypeQBStdCause.dispatched st n i ->
 RobEnqueue.active st i /\ StqFastTypeQRank.req st i=true /\ (StqFastTypeQOrigin.kind st i=6 \/ StqFastTypeQOrigin.kind st i=18) /\
 lane st i=index st i /\ SqNextControl.fresh st (lane st i)=true.
Proof.
 intros H I (p&P&_&T). destruct (StqFastTypeQBStdDispatch.dispatch _ _ H p i P I T) as [A [W R]].
 destruct (classify _ _ _ H I W) as [K M].
 pose proof (StqFastTypeQAddress.location d st H i I M) as Y.
 split;[exact A|]. split;[exact R|]. split;[exact K|]. split;[exact Y|].
 rewrite Y. exact (StqFastTypeQCursor.assigned _ _ H _ (StqFastTypeQGrant.enough _ _ H i A R)).
Qed.
Lemma once start env s t k m n p q :
 DutTrace.legal start env s n -> (m<n)%nat ->
 StqDataIssue.supported p -> send_at env s m p ->
 StqDataIssue.supported q -> routed env s m p t k -> routed env s n q t k -> False.
Proof.
 intros L M P [_ E] Q (i&I&R&W) (j&J&T&U).
 pose proof (proj1 (earlier _ _ _ _ _ _ U)) as A.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct W as [B [K (w&V&X&Y)]].
 destruct (proj2 (proj2 U)) as (v&Z&D&C).
 pose proof (StqFastTypeQBDCompact.selected_index _ _ H _ _ K V Y) as F.
 pose proof (StqFastTypeQBDCompact.selected_index _ _ H _ _ K Z C) as G.
 assert (w=v) by lia. subst v.
 pose proof (StqFastTypeQBDPort.unique _ _ _ _ _ H V I J X D) as O. subst i.
 pose proof (proj1 B).
 exact (StqFastTypeQBDOnce.once _ _ _ _ _ _ _ m _ _ L J U Q T ltac:(lia) P E R).
Qed.
Definition owns (s:nat->IFF) j i a t k :=
 (a<=S t)%nat /\ StqFastTypeQLink.lane (fst (s (S t))) k=qid s j i.
Lemma owner start env s j i a b m p t k :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 span env s j i a b -> (m<j)%nat -> routed env s m p t k -> owns s j i a t k ->
 S t=a /\ k=b /\ StqFastTypeQOrigin.kind (fst (s (S t))) k=6.
Proof.
 intros L N [_ [A [B G]]] M [n [_ [_ [R [K D]]]]] [X Y].
 assert (J:(0<S t<j)%nat) by (pose proof (proj1 R);lia).
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (issue _ _ _ _ H K D) as (I&V&C&P&F).
 rewrite Y in P,F. unfold qid in P,F.
 assert (U:S t=a).
 { destruct (Nat.eq_dec (S t) a) as [Z|Z];[exact Z|].
   pose proof (proj2 (proj2 (G (S t) ltac:(lia))) ltac:(lia)). congruence. }
 subst a. split;[reflexivity|]. split.
 - exact (StqFastTypeQExact.unique _ _ _ _ (conj I (conj V (eq_sym P))) B).
 - destruct C as [W|W];[exact W|exfalso;exact (N _ _ J I V W)].
Qed.
Definition fresh env s j i a :=
 forall m p,(a<=m /\ S m<j)%nat -> std s j i (S m)=Some p ->
 forall t k,routed env s m p t k -> (a<=S t)%nat.
Lemma actual start env s j i a b m p :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 fresh env s j i a -> (a<=m /\ S m<j)%nat -> std s j i (S m)=Some p ->
 StqDataIssue.supported p /\ send_at env s m p /\ exists t,S t=a /\ routed env s m p t b.
Proof.
 intros L N B F M W. destruct (data_hit _ _ _ _ _ _ _ _ _ L B M W) as [P [T Z]].
 split;[exact P|]. split;[exact T|].
 pose proof (proj1 (proj2 B)) as J.
 destruct (StqFastTypeQBDAccepted.exists_route _ _ _ m _
  (MatchPath.earlier _ _ _ _ m L ltac:(lia)) ltac:(lia) P (proj2 T)) as (t&k&X).
 pose proof (proj1 (issued _ _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S m) L ltac:(lia)) P T Z)) as Y0.
 pose proof (proj1 (StqFastTypeQBDTags.tags _ _ _ _ _ m p _ _ L ltac:(lia) P Y0 X)) as S0.
 pose proof (conj (F m p M W _ _ X) S0) as Y.
 destruct (owner _ _ _ _ _ _ _ m _ _ _ L N B ltac:(lia) X Y) as [A [D _]].
 subst k. exists t. auto.
Qed.
End StqFastTypeQBDBound.
