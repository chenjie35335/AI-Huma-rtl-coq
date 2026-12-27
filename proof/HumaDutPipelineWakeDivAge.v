From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWakeDivPins.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPipelineWakeDivGo HumaDutPipelineWakeDivIssue
 HumaDutPipelineWakeDivEdge HumaDutGprPermit HumaDutStqFastTypeQBWakeBroadcast.
Module PipelineWakeDivAge.
Import PipelineWakeDivEdge PipelineWakeDivIssue MatchDecodeBus.
Definition step env (s:nat->IFF) b p u r :=
 powered (env r)=true /\ flag (fst(s r)) 89879=false /\
 masked (fst(s r)) b (fst(s(S r))) (if Nat.eqb r p then bits (fst(s p)) u else PipelineWakeDivEdge.mask (fst(s r)) b).
Definition history env (s:nat->IFF) b k p u :=
 (0<p<k)%nat /\ accepted (fst(s p)) u /\
 (forall r,(p<=r<k)%nat -> step env s b p u r).
Lemma rewind init env s k b :
 DutTrace.legal init env s k -> (0<k)%nat -> valid (fst(s k)) b=true ->
 exists p u,history env s b k p u /\ tag (fst(s k)) b=dest (fst(s p)) u /\
 Z.of_nat k+time (fst(s k)) b=Z.of_nat p+16.
Proof.
 induction k as [|k IH];[lia|]. intros L K V.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (edge _ _ _ _ _ L V) as [R [F A]].
 assert (B:(0<k)%nat) by (destruct k;[rewrite (GprPermit.reset0 _ _ _ _ L) in R;discriminate|lia]).
 destruct A as [(Y&T&E&M)|(X&D&T&E&M)].
 - destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (sent _ _ _ H Y) as (u&U&N&Z&Q).
   exists k,u. split;[|split;[exact (eq_trans E Z)|rewrite T,N;lia]].
   split;[lia|]. split;[exact U|].
   intros r Y0. replace r with k by lia. unfold step. rewrite Nat.eqb_refl,<-Q.
   exact (conj R (conj F M)).
 - destruct (IH P B X) as (p&u&[W [Z G]]&Tag&Time).
   exists p,u. split;[|split;[exact (eq_trans E Tag)|lia]].
   split;[lia|]. split;[exact Z|]. intros r Y0.
   destruct (Nat.eq_dec r k) as [->|];[|apply G;lia].
   unfold step. rewrite (proj2 (Nat.eqb_neq k p) ltac:(lia)).
   exact (conj R (conj F M)).
Qed.
Import StqFastTypeQBWakeBroadcast.
Theorem issued init env s k i v :
 DutTrace.legal init env s k -> (0<k)%nat -> (i=6 \/ i=7)%nat ->
 flag (fst(s k)) (id (live (lane i)))=true -> pick (fst(s k)) 7 (tag (lane i))=v ->
 exists p u b, history env s b k p u /\ dest (fst(s p)) u=v /\ k=(p+16)%nat.
Proof.
 intros L K I F E.
 assert (Y:exists b,flag (fst(s k)) (id (PipelineWakeDivPins.fire b))=true /\ PipelineWakeDivEdge.tag (fst(s k)) b=v).
 { destruct I as [->| ->];[exists false|exists true];exact (conj F E). }
 destruct Y as (b&A&B). destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineWakeDivGo.detect _ _ b H A) as [G Q].
 destruct (rewind _ _ _ k b L K G) as (p&u&X&Y&T).
 change (time (fst(s k)) b=0) in Q.
 exists p,u,b. split;[exact X|]. split;[exact (eq_trans (eq_sym Y) B)|lia].
Qed.
End PipelineWakeDivAge.
