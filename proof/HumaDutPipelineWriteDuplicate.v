From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuPort.
From Huma Require Import HumaDutPipelineWriteConflict HumaDutExLoadQueue
 HumaDutNpcDeepLdIqLsuPriority.
Module PipelineWriteDuplicate.
Import PipelineWriteConflict NpcDeepLdIqLsuPort NpcDeepLdIqLsuPriority ExLoadQueue.
Definition index_of r:=Z.to_nat (id (first r)-245599).
Definition direct st i:=flag st (94362+2*(Z.of_nat i-14))=true.
Definition routes:=map index_of lanes.
Lemma layout r : In r lanes -> let i:=index_of r in
 (14<=i<18)%nat /\ id (first r)=bank_id i /\ id (live_in r)=94362+2*(Z.of_nat i-14).
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat constructor;lia.
Qed.
Lemma sources st q : duplicate st q ->
 exists i k,(14<=i<18 /\ 14<=k<18 /\ i<>k)%nat /\
 direct st i /\ direct st k /\ word st (bank_id i)=q /\ word st (bank_id k)=q.
Proof.
 intros (r&u&xs&D).
 assert (Unique:NoDup (map index_of (inputs st q))).
 { assert (U:NoDup (map index_of lanes)) by (change (NoDup [17;16;15;14]%nat);repeat constructor;simpl;intuition lia).
   unfold inputs. generalize lanes U. clear. intros ls U. induction ls as [|l ls IH];[constructor|].
   inversion U;subst. cbn [filter]. destruct (matches st q l).
   - constructor;[|auto]. intro W. apply in_map_iff in W as (v&E&I).
     rewrite filter_In in I. apply H1. rewrite <-E. now apply in_map.
   - auto. }
 rewrite D in Unique.
 assert (Match:forall v,In v (r::u::xs) ->
   (14<=index_of v<18)%nat /\ direct st (index_of v) /\ word st (bank_id (index_of v))=q).
 { intros v H. rewrite <-D in H. apply filter_In in H as [I J].
   destruct (layout v I) as [R [F A]].
   unfold matches in J. rewrite andb_true_iff,Z.eqb_eq,F,A in J. exact (conj R J). }
 destruct (Match r ltac:(now left)) as [R [F B]].
 destruct (Match u ltac:(right;now left)) as [T [G C]].
 exists (index_of r),(index_of u). split;[|auto].
 split;[exact R|]. split;[exact T|]. intro Eq.
 inversion Unique;subst. apply H1. left;now symmetry.
Qed.
End PipelineWriteDuplicate.
