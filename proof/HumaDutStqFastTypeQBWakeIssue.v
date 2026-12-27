From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.

From Huma Require Import HumaDutStqDataTag.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldGrant HumaDutStqFastGate HumaDutWbRobCommit
 HumaDutStqDataPath HumaDutBus.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldWideTime.
Module StqFastTypeQBWakeIssue.
Import StqFastTypeQBFwdRoute StqFastGate StqDataPath Bus StqFastTypeQBHeldTime
 StqFastTypeQBHeldWideTime.
Lemma issue init env s k a t :
 DutTrace.legal init env s t -> (k<t)%nat -> ready env s k t -> pressure s k a t ->
 fast (fst(s k)) a=true ->
 exists q,(k<=q<=S k /\ q<t)%nat /\ fast (fst(s q)) a=true /\ exists n z,StateNextProducer.int_result (fst(s q)) n a z.
Proof.
 intros L B R P F. unfold fast in F. apply existsb_exists in F as (c&M&G).
 apply In_nth with (d:=Producer None (Tap 0 1 None 0 0) None) in M as [i [N E]].
 change (feed i=c) in E. subst c. change (i<27)%nat in N.
 assert (I:(4<=i)%nat).
 { do 4 (destruct i as [|i];[discriminate G|]). lia. }
 assert (X:exists q,(k<=q<=S k /\ q<t)%nat /\ priority (fst(s q)) i /\
    StqDataMerge.hit (fst(s q)) a (feed i)=true).
 { destruct (StqFastTypeQBHeldLocked.decide (fst(s k)) i) as [Y|D].
   - exists k. split;[lia|auto].
   - destruct (P i ltac:(lia) G D) as [T C].
     destruct (retry _ _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S k)) L ltac:(lia))
       (fun p Y=> R p ltac:(lia)) G D C) as [A [Q _]].
     exists (S k). split;[lia|auto]. }
 destruct X as (q&Y&V&H). exists q. split;[exact Y|].
 split;[apply existsb_exists;exists (feed i);split;[apply nth_In;exact N|exact H]|].
 destruct (R q ltac:(lia)) as [U Z].
 pose proof (StqDataTag.prefix _ _ _ _ q L ltac:(lia)) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d D].
 destruct (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
   (WbRobCommit.running _ _ _ _ Q U) Z N V H) as (w&l&r&M1&C&D0).
 pose proof (proj1 (StqFastPath.packet _ _ _ _ _ _ _ D M1 C H)) as A.
 eexists _,_. exists w,l,r. exact (conj M1 (conj D0 (conj A (conj eq_refl eq_refl)))).
Qed.
End StqFastTypeQBWakeIssue.
