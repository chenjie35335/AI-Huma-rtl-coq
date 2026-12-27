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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate.

From Huma Require Import HumaDutPipelineEpochLaunch HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochResident HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochFirst.

From Huma Require Import HumaDutPipelineEpochFive.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineEpochRate.

From Huma Require Import HumaDutPipelineEpochDistinct.
Import PipelineEpochRate.

Module PipelineEpochRapid.
Lemma last s q a b:(a<=b)%nat ->
 (rapid s q a=rapid s q b /\ (forall y,(a<y<=b)%nat -> short s q y=false)) \/
 (exists u,(a<u<=b)%nat /\ short s q u=true /\ rapid s q b=rapid s q u /\
 forall y,(u<y<=b)%nat -> short s q y=false).
Proof.
 induction b as [|b IH];intros T.
 - replace a with O by lia. left. split;[reflexivity|intros;lia].
 - destruct (Nat.eq_dec a (S b)) as [->|D];[left;split;[reflexivity|intros;lia]|].
   destruct (short s q (S b)) eqn:E.
   + right. exists (S b). split;[lia|]. split;[exact E|]. split;[reflexivity|intros;lia].
   + assert (R:rapid s q (S b)=rapid s q b) by (cbn [rapid];rewrite E;cbn [Z.b2z];lia).
     destruct (IH ltac:(lia)) as [[U V]|(u&X&Y&Z&W)].
     * left. split;[lia|]. intros y H. destruct (Nat.eq_dec y (S b)) as [->|F];[exact E|apply V;lia].
     * right. exists u. split;[lia|]. split;[exact Y|]. split;[lia|].
       intros y H. destruct (Nat.eq_dec y (S b)) as [->|F];[exact E|apply W;lia].
Qed.
Lemma hit s q u:short s q u=true -> (3<=u)%nat /\ sent s q (u-3)%nat=true /\ alloc s q u=true.
Proof. unfold short. destruct (3<=?u)%nat eqn:X;[rewrite andb_true_iff;apply Nat.leb_le in X;auto|discriminate]. Qed.
Lemma fresh s q u:alloc s q u=true -> 1<=pulse (fst(s u)) q.
Proof. unfold alloc,pulse. intros ->. destruct (PipelineEpochStep.launch _ _);cbn;lia. Qed.
Lemma issued s q u:sent s q u=true -> 1<=pulse (fst(s u)) q.
Proof. unfold sent,pulse. intros ->. destruct (LdOwnerUpdate.allocated (fst(s u)) q);cbn;lia. Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat) (q:Z).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h) (Q:0<=q<64).
Lemma next a b:(0<a<=b /\ b<h)%nat ->
 (forall u,(a<=u<=b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 alloc s q a=true -> sent s q b=true -> (a+2<=b)%nat.
Proof.
 intros T P A B. destruct (Nat.eq_dec a b) as [<-|Y].
 - destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia))) as [d H].
   destruct (PipelineEpochLaunch.source _ _ _ H Q B) as (z&F&M&G).
   pose proof (PipelineEpochResident.occupied _ _ _ _ z
     (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia))
     ltac:(intros c e U;apply N;lia) ltac:(lia) F M) as U.
   unfold NpcDeepLdIqLsuPairs.index in U. rewrite G in U.
   pose proof (PipelineEpochFirst.empty _ _ _ _ _ a L N ltac:(lia) Q ltac:(lia)). unfold alloc in A. congruence.
 - destruct (Nat.eq_dec (S a) b) as [<-|Z];[|lia].
   pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))).
   pose proof (fresh _ _ _ A). pose proof (issued _ _ _ B). lia.
Qed.
Lemma separate a b:(0<a<b /\ b<h)%nat ->
 (forall u,(a<=u<=b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 alloc s q a=true -> short s q b=true -> (a+5<=b)%nat.
Proof.
 intros T P A B. destruct (hit _ _ _ B) as [U [F G]].
 destruct (Nat.eq_dec (S a) b) as [<-|Z].
 - pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q a ltac:(lia) (P a ltac:(lia)) (P (S a) ltac:(lia))).
   pose proof (fresh _ _ _ A). pose proof (fresh _ _ _ G). lia.
 - destruct (Nat.eq_dec (S(S a)) b) as [<-|D].
   + pose proof (PipelineEpochDistinct.allocated _ _ _ a q
        (WbRobRetained.prefix _ _ _ _ (S(S(S a))) L ltac:(lia))
        ltac:(intros c e U0;apply N;lia) ltac:(lia) Q (P a ltac:(lia)) (P (S a) ltac:(lia)) A).
     unfold alloc in G. congruence.
   + pose proof (next a (b-3)%nat ltac:(lia) ltac:(intros;apply P;lia) A F). lia.
Qed.

Lemma many n a b:(0<a<=b /\ b<h)%nat ->
 (forall u,(a<=u<=b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 alloc s q a=true -> Z.of_nat n<=rapid s q b-rapid s q a ->
 exists c,(a+5*n<=c<=b)%nat /\ alloc s q c=true /\
 ((c=a+5*n)%nat -> forall y,(0<y<=n)%nat -> short s q (a+5*y)%nat=true).
Proof.
 revert b. induction n as [|n IH];intros b T P A M.
 - exists a. split;[lia|]. split;[exact A|intros;lia].
 - destruct (last s q a b ltac:(lia)) as [[D _]|(c&C&F&G&_)].
   + lia.
   + destruct c as [|c];[lia|].
     assert (V:Z.of_nat n<=rapid s q c-rapid s q a).
     { rewrite G in M. cbn [rapid] in M. rewrite F in M. cbn [Z.b2z] in M. lia. }
     destruct (IH c ltac:(lia) ltac:(intros;apply P;lia) A V) as (x&X&Y&Z).
     pose proof (separate x (S c) ltac:(lia) ltac:(intros;apply P;lia) Y F) as B.
     exists (S c). split;[lia|]. split;[exact (proj2 (proj2 (hit _ _ _ F)))|].
     intros E y U. destruct (Nat.eq_dec y (S n)) as [->|D].
     * rewrite <-E. exact F.
     * apply Z;lia.
Qed.
Theorem minimum n a b:(0<a<=b /\ b<h)%nat ->
 (forall u,(a<=u<=b)%nat -> MatchDecodeBus.powered (env u)=true) ->
 alloc s q a=true -> sent s q b=true -> Z.of_nat n<=rapid s q b-rapid s q a ->
 (a+5*n+2<=b)%nat /\
 ((b=a+5*n+2)%nat -> forall y,(y<=n)%nat ->
  alloc s q (a+5*y)%nat=true /\ sent s q (a+5*y+2)%nat=true).
Proof.
 intros T P A B M. destruct (many n a b T P A M) as (c&C&F&G).
 pose proof (next c b ltac:(lia) ltac:(intros;apply P;lia) F B) as D.
 split;[lia|]. intros E y U. split.
 - destruct y as [|y];[replace (a+5*0)%nat with a by lia;exact A|].
   exact (proj2 (proj2 (hit _ _ _ (G ltac:(lia) (S y) ltac:(lia))))).
 - destruct (Nat.eq_dec y n) as [->|K];[rewrite <-E;exact B|].
   replace (a+5*y+2)%nat with (a+5*S y-3)%nat by lia.
   exact (proj1 (proj2 (hit _ _ _ (G ltac:(lia) (S y) ltac:(lia))))).
Qed.

End Trace.
End PipelineEpochRapid.
