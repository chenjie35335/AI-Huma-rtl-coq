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

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaStage HumaDutStqStaFields.
From Huma Require Import HumaDutNpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRouteVA HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBSingleControl
 HumaDutStqFastTypeQBSingleUnique HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQPlain
 HumaDutFrontRetired HumaDutNpcDeepStaTlbStore HumaDutMatchPath.
Module NpcDeepStaTlbVaddr.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Lemma latest env s j i a b m p k:
 span env s j i a b -> last (sta env s j i) a j m p -> (S m<k<=j)%nat ->
 StqStaHistory.addr env s k (qid s j i)=StqStaReplay.va env s (S m) p.
Proof.
 intros B [[A J] [X Y]]. unfold sta in X,Y. unfold StqStaHistory.addr.
 pose proof (StqFastTypeQBPayloadRoutes.unchanged _ _ _ _ _ _ B) as Z0.
 induction k as [|k IH];intros R;[lia|].
 cbn [StqStaHistory.follow]. unfold StqStaHistory.virtual at 1.
 rewrite (Z0 k ltac:(lia)). destruct (Nat.eq_dec k (S m)) as [->|D].
 - rewrite X. change (StqStaReplay.va env s (S m) p mod 2^32=StqStaReplay.va env s (S m) p).
   unfold StqStaReplay.va. now rewrite Z.mod_mod by lia.
 - rewrite (Y k ltac:(lia)). exact (IH ltac:(lia)).
Qed.
Lemma active env s j q p:StqStaStage.member_port p -> StqStaReplay.hit env s j q p=true ->
 StqStaReplay.winner env s j q<>None.
Proof.
 unfold StqStaReplay.winner. intros [<-|[<-|[<-|[]]]] R;rewrite R;
 repeat match goal with |- context [if ?c then _ else _] =>destruct c end; discriminate.
Qed.
Lemma sends init env s j i a b m p:
 DutTrace.legal init env s j -> span env s j i a b -> (a<=m /\ S m<j)%nat ->
 StqStaStage.member_port p -> StqStaReplay.hit env s (S m) (qid s j i) p=true ->
 trigger env s m p /\ links s j i m p.
Proof.
 intros L B X P A.
 unfold StqStaReplay.hit in A. cbv zeta in A. rewrite !andb_true_iff,!Z.eqb_eq in A.
 destruct A as [[[V Q] R] _]. pose proof (address _ _ _ m p (MatchPath.earlier _ _ _ _ (S m) L ltac:(lia)) P V) as D.
 split;[exact D|]. destruct D as [G U].
 cbn [StqStaReplay.replay] in Q,R. rewrite G,U in Q,R.
 unfold qid in R. rewrite (proj1 (proj2 (held _ _ _ _ _ _ _ L B) (S m) ltac:(lia))) in R. exact (conj Q R).
Qed.
Theorem history init env s j i a b m p k n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 last (sta env s j i) a j m p -> (S m<=k<j)%nat -> NpcDeepStaTlbStore.selected env s j i k n ->
 let v:=StqStaRequest.request_at env s k (NpcDeepStaTlbLane.path_at n) in
 (S m<k /\ v=StqStaReplay.va env s (S m) p)%nat \/
 (k=S m /\ exists l,StqStaStage.member_port l /\ StqStaReplay.hit env s (S m) (qid s j i) l=true /\
 trigger env s m l /\ links s j i m l /\ v=StqStaReplay.va env s (S m) l).
Proof.
 intros L N B M R [I [G _]] v.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as Lk.
 destruct (NpcDeepStaTlbRouteVA.route _ _ _ _ _ _ Lk (proj1 (held _ _ _ _ _ _ _ L B)) I G)
  as [[A T]|(l&Q&H&V)].
 - pose proof (proj1 M) as Y.
   destruct (proj1 (StqFastTypeQBSingleControl.reached _ _ _ _ _ _ _ k L B ltac:(lia)) A) as (u&r&U&W).
   pose proof (StqFastTypeQBSingleClosed.history _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N) i a b B) as F.
   assert (D:(S m<k)%nat).
   { destruct (lt_dec u (S m)) as [P|P];[|lia].
     pose proof (StqFastTypeQBSingleUnique.single _ _ _ _ _ _ _ u r L N B F ltac:(lia) W (S m) ltac:(lia)) as X.
     rewrite (proj1 (proj2 M)) in X. discriminate X. }
   left. exact (conj D (eq_trans T (latest env s j i a b m p k B M ltac:(lia)))).
 - assert (E:k=S m).
   { destruct (Nat.eq_dec k (S m));[assumption|].
     exfalso. exact (active _ _ _ _ _ Q H (proj2 (proj2 M) k ltac:(lia))). }
   subst k. pose proof (sends _ _ _ _ _ _ _ m _ L B (proj1 M) Q H) as [D Y].
   right. split;[reflexivity|]. exists l. exact (conj Q (conj H (conj D (conj Y V)))).
Qed.
End NpcDeepStaTlbVaddr.
