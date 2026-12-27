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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutStateNextPriority.
From Huma Require Import HumaDutSpecTimeline.
From Huma Require Import HumaDutStateNextPriority.

From Huma Require Import HumaDutStqFastTypeQBDMux.

From Huma Require Import HumaDutStqFastTypeQBDBySelect HumaDutStqFastTypeQBDLookup
 HumaDutStqFastTypeQBDByMerge HumaDutSpecTimeline.
From Huma Require Import HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDRename.
Module StqFastTypeQBDLatest.

Import StqFastTypeQBDBySelect StateNextPriority StqFastTypeQBDByBranch.
Lemma masks: forallb (fun n=>forallb (fun k=>
 negb (firstbit (Z.of_nat n)=?2^Z.of_nat k) ||
   (Z.testbit (Z.of_nat n) (Z.of_nat k) &&
   forallb (fun h=>negb (Z.testbit (Z.of_nat n) (Z.of_nat h))) (seq 0 k))) (seq 0 8)) (seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma least z k:0<z<256 -> (k<8)%nat -> firstbit z=2^Z.of_nat k ->
 Z.testbit z (Z.of_nat k)=true /\ forall h,(h<k)%nat -> Z.testbit z (Z.of_nat h)=false.
Proof.
 intros B K Y. pose proof (proj1 (forallb_forall _ _) masks (Z.to_nat z) ltac:(apply in_seq;lia)) as T.
 apply forallb_forall with (x:=k) in T;[|apply in_seq;lia].
 rewrite Z2Nat.id,Y,Z.eqb_refl in T by lia. cbn [negb orb] in T. apply andb_prop in T as [A W].
 split;[exact A|]. intros h H. apply forallb_forall with (x:=h) in W;[now apply negb_true_iff|apply in_seq;lia].
Qed.
Definition newest st i j:=(j<i)%nat /\ earlier st i j=true /\
 forall h,(j<h<i)%nat -> earlier st i h=false.
Theorem bypass d st i :
 observed d st -> (i<8)%nat -> StqFastTypeQBDMux.hit st i=true ->
 exists j,newest st i j /\ StqFastTypeQBDMux.bypass st i=SpecTimeline.allocation st j.
Proof.
 intros H I X. destruct (StqFastTypeQBDBySelect.select _ _ H _ I X) as (j&J&A&F).
 exists j. split;[|exact (StqFastTypeQBDByMerge.result _ _ H _ _ I J A)].
 destruct (StqFastTypeQBDBySelect.vector _ _ H _ I X) as [B T].
 destruct (least _ (7-j)%nat B ltac:(lia) (eq_trans (eq_sym T) A)) as [Y Q].
 split;[exact J|]. split;[rewrite <- (lookup_bit _ _ H _ _ I J);exact Y|].
 intros h M. rewrite <- (lookup_bit _ _ H i h I ltac:(lia)). apply Q. lia.
Qed.
Definition picked st i v:=
 (exists j,newest st i j /\ v=SpecTimeline.allocation st j) \/
 ((forall j,(j<i)%nat -> earlier st i j=false) /\ v=StqFastTypeQBDLookup.mapped st (StqFastTypeQBDLookup.rd st i)).
Theorem source d st i :
 observed d st -> (i<8)%nat -> flag st (id (StqFastTypeQBDMux.floating i))=false ->
 0<=StqFastTypeQBDLookup.rd st i<33 -> picked st i (StqFastTypeQBDRename.selected st i).
Proof.
 intros H I D B. rewrite (StqFastTypeQBDMux.mux _ _ _ H I), D.
 unfold StqFastTypeQBDMux.old. destruct (StqFastTypeQBDMux.hit st i) eqn:A.
 - left. exact (bypass _ _ _ H I A).
 - right. exact (conj (StqFastTypeQBDByBranch.empty _ _ H _ I A) (StqFastTypeQBDLookup.lookup _ _ _ H I B)).
Qed.
End StqFastTypeQBDLatest.
