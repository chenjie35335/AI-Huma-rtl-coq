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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus HumaDutNpcDeepLdIqLsuStage.

From Huma Require Import HumaDutPipelineL1Slots.

From Huma Require Import HumaDutPipelineL1Rank.
From Huma Require Import HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutRobFlags HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaReplay HumaDutPipelineLoadPaRead HumaDutPipelineRetryCause HumaDutExLoadPort HumaDutExLoadArray HumaDutLdOwnerRead HumaDutExLoadMeta HumaDutPc.
Module PipelineLoadPaCached.
Import NpcDeepLdIqLsuStage PipelineL1Slots PipelineL1Rank PipelineLoadPaSource PipelineLoadPaReplay ExLoadPort.
Definition inv u:=nth (u-4)%nat [L 95929 109 526;L 95933 109 527;L 95936 109 528;L 95939 109 529] (L 0 0 0).
Definition check st u:= if (u<?4)%nat then 1 else word st (id (inv u)).
Lemma fields i:(14<=i<18)%nat -> PipelineL1Bus.field (tree i) 83 1=
 Some (fun st=>choose st (gs i) (check st)).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma replay d st q u:observed d st -> routed d st -> 0<=q<64 -> (4<=u<8)%nat ->
 q=word st (packet u) -> (word st (id (inv u))=?1)=false -> word st (LdOwnerRead.ff q 8) mod 2=1.
Proof.
 intros H R B U P G. destruct (PipelineLoadPaReplay.pins _ U) as [Y [A [D E]]].
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ A)) as V. rewrite D,<-P in V.
 pose proof (ExLoadMeta.access d st H _ _ Y R B ltac:(rewrite D;exact V)) as M.
 assert (W:drives (inv u) 1 (VExprUniOp VUniNot (tap_expr 1 (t (outer (rp u)) 185 102))) /\ proper 1 (t (outer (rp u)) 185 102)).
 { assert (u=4%nat \/ u=5%nat \/ u=6%nat \/ u=7%nat) as [->|[->|[->| ->]]] by lia;vm_compute;repeat constructor;discriminate. }
 pose proof (PipelineRetryCause.invert _ _ H _ _ _ (proj1 W) (RobFlags.bit_at _ _ H _ (proj2 W))) as F.
 pose proof (ReadRoute.bit_value _ _ _ _ F) as A0. unfold flag in A0. rewrite G in A0.
 symmetry in A0. apply negb_false_iff in A0. apply Z.eqb_eq in A0.
 change (StqWrite.cut (word st (id (outer (rp u)))) 102 1=1) in A0.
 rewrite M in A0.
 pose proof (ExLoadArray.fields _ B) as X. unfold ExLoadArray.layout in X. rewrite !andb_true_iff in X.
 exact (eq_trans (eq_sym (ExLoadArray.field_value st q 102 8 1 1 B ltac:(tauto) ltac:(lia) ltac:(lia))) A0).
Qed.
Lemma skipped d st i q:observed d st -> routed d st -> 0<=q<64 -> (14<=i<18)%nat ->
 pick st 6 (entry (line1 i))=q -> (pick st 1 (v (line1 i))=?1)=true ->
 (pick st 1 (ask (line1 i))=?1)=false ->
 exists u,(4<=u<8)%nat /\ pick st 1 (active u)=1 /\ q=word st (packet u) /\ word st (LdOwnerRead.ff q 8) mod 2=1.
Proof.
 intros H R B I J V S0. apply Z.eqb_eq in V.
 destruct (PipelineL1Slots.pins i I) as (Y&W&Expr&Live&Addr).
 pose proof (proj2 (PipelineL1Bus.eval d st (tree i) H Y)) as D. rewrite W,Expr in D.
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&[At _]&_).
 pose proof (ExLoadMux.write d st H (src (line1 i)) 86 _ At D) as Eq.
 change (StqWrite.cut (word st (id (src (line1 i)))) 85 1=1) in V.
 rewrite Eq, (PipelineL1Bus.slice d st (tree i) 85 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Live) in V.
 destruct (witness st (gs i) V) as (u&U&F&M).
 assert (Len:List.length (gs i)=8%nat).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Len in U,F. destruct (slot _ _ _ u H I U F) as [G R0].
 change ((StqWrite.cut (word st (id (src (line1 i)))) 83 1=?1)=false) in S0.
 rewrite Eq,(PipelineL1Bus.slice _ _ _ 83 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) (fields _ I)),M in S0.
 unfold check in S0. destruct (Nat.ltb_spec u 4);[discriminate|].
 assert (P:q=word st (packet u)).
 { rewrite <-J. change (StqWrite.cut (word st (id (src (line1 i)))) 77 6=word st (packet u)).
   rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 77 6 _ H Y ltac:(lia) ltac:(lia)
    ltac:(lia) Addr) (M _)). }
 exists u. split;[lia|]. split;[exact G|]. split;[exact P|]. exact (replay _ _ _ u H R B ltac:(lia) P S0).
Qed.
End PipelineLoadPaCached.
