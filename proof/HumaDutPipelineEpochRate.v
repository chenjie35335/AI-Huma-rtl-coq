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

From Huma Require Import HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochNonempty HumaDutPipelineEpochFive.
Module PipelineEpochRate.
Section Count.
Variables (s:nat->IFF) (q:Z).
Definition sent t:=PipelineEpochStep.launch (fst(s t)) q.
Definition alloc t:=LdOwnerUpdate.allocated (fst(s t)) q.
Definition short t:=if (3<=?t)%nat then sent (t-3)%nat && alloc t else false.
Fixpoint rapid (t:nat):Z:=match t with
 |O=>0
 |S u=>rapid u+Z.b2z (short (S u))
 end.
Lemma monotone a b:(a<=b)%nat -> rapid a<=rapid b.
Proof.
 induction b as [|b IH];intro T;[assert (a=0)%nat by lia;subst;lia|].
 destruct (Nat.eq_dec a (S b)) as [->|D];[lia|]. specialize (IH ltac:(lia)).
 cbn [rapid]. destruct (short (S b));cbn;lia.
Qed.
Lemma prev a b:(a<b)%nat -> 1<=pulse (fst(s a)) q ->
 exists u,(a<=u<b)%nat /\ 1<=pulse (fst(s u)) q /\ count s q (S u) b=0.
Proof.
 induction b as [|b IH];intros T X;[lia|].
 destruct (Z_lt_dec 0 (pulse (fst(s b)) q)) as [P|P].
 - exists b. unfold count. repeat split;lia.
 - assert (a<b)%nat by (destruct (Nat.eq_dec a b);[subst;lia|lia]).
   destruct (IH H X) as (u&U&Y&Z). exists u. pose proof (limits (fst(s b)) q).
   unfold count in *. cbn [total] in *. repeat split;lia.
Qed.
Variables (init:State) (env:nat->State) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h) (Q:0<=q<64).
Lemma gap u b: (0<u<b /\ b<h)%nat ->
 (forall t,(u<=t<=b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 1<=pulse (fst(s u)) q -> 1<=pulse (fst(s b)) q ->
 3 + Z.b2z (sent u) - Z.b2z (sent b) <= Z.of_nat (b-u) + (rapid b-rapid u).
Proof.
 intros T P A B. pose proof (monotone u b ltac:(lia)) as G.
 assert (D:(u+2<=b)%nat).
 { destruct (Nat.eq_dec (S u) b) as [<-|D];[|lia].
   pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q u ltac:(lia) (P u ltac:(lia)) (P (S u) ltac:(lia))). lia. }
 destruct (Nat.eq_dec (u+2) b) as [E|E].
 - replace b with (S(S u)) in * by lia.
   pose proof (PipelineEpochNonempty.safe _ _ _ u q (WbRobRetained.prefix _ _ _ _ (S(S(S u))) L ltac:(lia))
    ltac:(intros x y W;apply N;lia) ltac:(lia) Q (P u ltac:(lia)) (P (S u) ltac:(lia))) as M.
   destruct (PipelineEpochFive.pair _ _ _ _ _ L N Q u ltac:(lia) (P u ltac:(lia)) (P (S u) ltac:(lia)) M A B) as [Y R].
   pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q u ltac:(lia) (P u ltac:(lia)) (P (S u) ltac:(lia))) as F.
   pose proof (limits (fst(s(S u))) q). unfold sent. rewrite R.
   unfold pulse at 1 in F. rewrite Y in F. destruct (PipelineEpochStep.launch (fst(s u)) q);cbn [Z.b2z] in F |- *;lia.
 - destruct (sent u) eqn:U,(sent b) eqn:V;try (cbn [Z.b2z];lia).
   destruct (Nat.eq_dec (u+3) b) as [R|R];[|cbn [Z.b2z];lia].
   assert (Y:alloc b=true).
   { change (1<=Z.b2z (alloc b)+Z.b2z (sent b)) in B. rewrite V in B. destruct (alloc b);[reflexivity|cbn in B;lia]. }
   assert (X:short b=true).
   { unfold short. replace (b-3)%nat with u by lia. rewrite U,Y. rewrite (proj2 (Nat.leb_le 3 b) ltac:(lia)). reflexivity. }
   destruct b as [|b];[lia|]. pose proof (monotone u b ltac:(lia)).
   cbn [rapid]. rewrite X. cbn [Z.b2z]. lia.
Qed.
Lemma sum a b:(0<a<=b /\ b<h)%nat ->
 (forall t,(a<=t<=b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 1<=pulse (fst(s a)) q -> 1<=pulse (fst(s b)) q ->
 3*count s q (S a) (S b)+Z.b2z (sent a)-Z.b2z (sent b)<=Z.of_nat (b-a)+(rapid b-rapid a).
Proof.
 induction b using lt_wf_ind. intros T P A B.
 destruct (Nat.eq_dec a b) as [->|D];[unfold count;lia|].
 destruct (prev a b ltac:(lia) A) as (u&U&V&W).
 pose proof (gap u b ltac:(lia) ltac:(intros;apply P;lia) V B) as G.
 specialize (H u ltac:(lia) ltac:(lia) ltac:(intros;apply P;lia) A V).
 destruct b as [|b];[lia|].
 pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q b ltac:(lia) (P b ltac:(lia)) (P (S b) ltac:(lia))) as F.
 pose proof (limits (fst(s b)) q). unfold count in *. cbn [total] in *. lia.
Qed.
Theorem weight a b m:(0<a<b /\ b<h)%nat ->
 (forall t,(a<=t<=b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 sent a=true -> sent b=true -> count s q (S a) (S b)=16*m ->
 48*m<=Z.of_nat (b-a)+(rapid b-rapid a).
Proof.
 intros T P A B C.
 assert (V:forall t,sent t=true -> 1<=pulse (fst(s t)) q).
 { unfold sent,pulse. intros t W. rewrite W. destruct (LdOwnerUpdate.allocated _ _);cbn;lia. }
 pose proof (sum a b ltac:(lia) P (V _ A) (V _ B)) as X. rewrite A,B,C in X. lia.
Qed.
End Count.
End PipelineEpochRate.
