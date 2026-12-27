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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchPath HumaDutMatchReplay.

From Huma Require Import HumaDutStqFastTypeQBOrigin.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.

From Huma Require Import HumaDutMatchPipeEdge.
From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutStqFastTypeQBDRename HumaDutStqFastTypeQBOrigin
 HumaDutStqFastTypeQBPayload HumaDutMatchReplay HumaDutMatchPath.
Module StqFastTypeQBDSample.

Import MatchDecodeBus MatchPipeEdge StqFastTypeQBDTag StqFastTypeQBDRename StqFastTypeQBPayload.
Definition sampling env (s:nat->IFF) a b r h :=
 (r<h<a)%nat /\ powered (env h)=true /\ take_rename (fst(s h))=true /\
 decode_time env s h=Some r /\
 (forall t,(h<t<a)%nat -> powered (env t)=true /\ take_rename (fst(s t))=false) /\
 decoded (fst(s h)) b=queued (fst(s r)) b.
Lemma prior env s h r : decode_time env s h=Some r -> (r<h)%nat.
Proof.
 induction h as [|h IH];[discriminate|]. cbn [decode_time].
 destruct (powered _);[|discriminate]. destruct (take_decode _).
 - intro E. inversion E. lia.
 - intro E. specialize (IH E). lia.
Qed.
Lemma held start env s a b r :
 DutTrace.legal start env s a -> (b<8)%nat -> rename_time env s a=Some r ->
 exists h,sampling env s a b r h /\ tag s a b=selected (fst(s h)) b.
Proof.
 intros L I. induction a as [|a IH];[discriminate|].
 rewrite (step _ _ _ _ _ L I). cbn [rename_time]. unfold MatchReplay.at_cycle.
 destruct (powered (env a)) eqn:P;[|discriminate].
 destruct (take_rename (fst(s a))) eqn:T;intro X.
 - pose proof (prior _ _ _ _ X) as Y. exists a. split;[|reflexivity].
   unfold sampling. split;[lia|]. refine (conj P (conj T (conj X (conj _ _)))).
   + intros t A. lia.
   + destruct a;[lia|]. pose proof (decode_replay _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) as D.
     rewrite X in D. exact D.
 - destruct (IH (DutEdge.previous _ _ _ _ L) X) as (h&[B [R [K [J [W D]]]]]&Q).
   exists h. split;[|exact Q]. split;[lia|]. refine (conj R (conj K (conj J (conj _ D)))).
   intros t U. destruct (Nat.eq_dec t a) as [->|];[auto|apply W;lia].
Qed.
Theorem replay start env s j i a b :
 DutTrace.legal start env s j -> span env s j i a b ->
 exists r h,StqFastTypeQBOrigin.accepted (fst(s r)) b /\ sampling env s a b r h /\
 tag s a b=selected (fst(s h)) b.
Proof.
 intros L [[_ [_ [A _]]] [B _]].
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as U.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U ltac:(lia) A) as (r&D&_&_&Y).
 destruct (held _ _ _ _ _ _ U (proj1 A) D) as (h&R&V). now exists r,h.
Qed.
End StqFastTypeQBDSample.
