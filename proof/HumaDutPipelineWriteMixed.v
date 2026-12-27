From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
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

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineWriteRows.

From Huma Require Import HumaDutPipelineWriteEvidence HumaDutPipelineOverlap.
Module PipelineWriteMixed.
Import PipelineWriteRows PipelineOverlap PipelineWriteEvidence.
Definition layout n:=let q:=Z.of_nat n in
 (bank false q=?id (lane q O)) && (bank true q=?id (lane q 1%nat)).
Lemma verified:forallb layout (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma aligned q:0<=q<64 -> bank false q=id (lane q O) /\ bank true q=id (lane q 1%nat).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold layout in W. rewrite Z2Nat.id,andb_true_iff,!Z.eqb_eq in W by lia. exact W.
Qed.
Lemma active st q:0<=q<64 -> mixed st q ->
 flag st (id (lane q O))=true /\ flag st (id (lane q 1%nat))=true.
Proof.
 intros Q (i&l&_&[_ [_ A]]&_&_&_&_&B). destruct (aligned q Q) as [X Y].
 rewrite <-X,<-Y. exact (conj A B).
Qed.
Lemma decision init env s p q : DutTrace.legal init env s p -> 0<=q<64 ->
 mixed (fst(s p)) q -> bitSlice (word (fst(s p)) (id (lane q 17%nat))) 12 15=4.
Proof.
 intros L Q M. destruct (ExLoadMux.frame _ _ _ _ L) as (d&H&U).
 destruct (active _ _ Q M) as [A B]. exact (overlap _ _ H U _ Q A B).
Qed.
End PipelineWriteMixed.
