From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqStage.

From Huma Require Import HumaDutStqFastTypeQBHeldIntTagStep HumaDutStqFastTypeQBDispatch
 HumaDutStqFastTypeQBTrace HumaDutPipelineOccupancy.
From Huma Require Import HumaDutStqFastTypeQBHeldIntFlow.
Module PipelineWakeBefore.
Import StqFastTypeQBHeldIntFlow.
Import GprIqLayout GprIqStage StqFastTypeQBHeldIntTagStep.
Theorem prior init env s k j m i b :
 DutTrace.legal init env s j -> (k<=j)%nat -> (i<64)%nat -> 0<=b<32 ->
 (forall q,(k<=q<j)%nat -> PipelineOccupancy.running env s q) ->
 (forall q,(k<q<=j)%nat -> GprIqStage.active (fst(s q)) i=false) ->
 let st:=fst(s k) in fired st m -> (number st m<7)%nat -> pick st 1 (put i (number st m))=1 ->
 contains (take (fst(s j)) i) b=true ->
 StqFastTypeQBTrace.tagged s (Nat.max (S k) j) b k m.
Proof.
 induction j as [|j IH]; intros L T I K P A st B J V G.
 - assert (E:k=O) by lia. subst k. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   unfold contains in G. rewrite (loaded _ _ _ _ H B I J V),
     (StqFastTypeQBDispatch.chosen _ _ H m _ (proj1 (proj1 B)) K),andb_true_iff,negb_true_iff in G.
   split;[exact (proj1 G)|]. intros x X. replace x with O by lia. exact (proj2 G).
 - destruct (Nat.eq_dec (S j) k) as [E|E].
   + subst k. destruct (Frame.at_edge _ _ _ _ L) as [d H].
     unfold contains in G. rewrite (loaded _ _ _ _ H B I J V),
       (StqFastTypeQBDispatch.chosen _ _ H m _ (proj1 (proj1 B)) K),andb_true_iff,negb_true_iff in G.
     split;[exact (proj1 G)|]. intros x X. replace x with (S j) by lia. exact (proj2 G).
   + unfold take in G. rewrite (A (S j) ltac:(lia)) in G.
     rewrite (proj2 (StqFastTypeQBHeldIntTagStep.step _ _ _ _ _ _ L I K (proj1 (P j ltac:(lia))))),
       andb_true_iff,negb_true_iff in G.
     destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) I K ltac:(intros;apply P;lia)
       ltac:(intros;apply A;lia) B J V (proj1 G)) as [D C].
     split;[exact D|]. intros x X. destruct (Nat.eq_dec x j) as [->|];[exact (proj2 G)|apply C;lia].
Qed.
End PipelineWakeBefore.
