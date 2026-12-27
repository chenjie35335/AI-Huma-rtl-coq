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
Module PipelineLoadPaSource.
Import NpcDeepLdIqLsuStage PipelineL1Slots PipelineL1Rank.
Definition lane u:=nth u [56579;56581;56582;56584;95818;95824;95831;95837] 0.
Definition value st u:=let w:=word st (lane u) in if Nat.ltb u 4 then w else StqWrite.cut w 103 32.
Lemma path i:(14<=i<18)%nat -> PipelineL1Bus.field (tree i) 45 32=
 Some (fun st=>choose st (gs i) (value st)).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma witness st xs:
 choose st xs (fun _=>1)=1 ->
 exists j,(j<List.length xs)%nat /\ flag st (id (nth (List.length xs-1-j) xs blank))=true /\
 (forall f,choose st xs f=f j).
Proof.
 induction xs as [|x xs IH];[discriminate|]. cbn [choose List.length]. destruct (flag st (id x)) eqn:F.
 - intro. exists (List.length xs). split;[lia|]. replace (S (List.length xs)-1-List.length xs)%nat with O by lia.
   exact (conj F (fun _=>eq_refl)).
 - intro X. destruct (IH X) as (j&J&H&D). exists j. split;[lia|].
   replace (S (List.length xs)-1-j)%nat with (S (List.length xs-1-j)) by lia. exact (conj H D).
Qed.

Lemma source d st i q:observed d st -> (14<=i<18)%nat ->
 NpcDeepLdIqLsuTlMux.target st q i=true ->
 exists u,(u<8)%nat /\ pick st 1 (active u)=1 /\ order st u=Z.of_nat i-14 /\
 q=word st (packet u) /\ PipelineLoadPaMode.virt st i=value st u.
Proof.
 intros H I X. unfold NpcDeepLdIqLsuTlMux.target in X. apply andb_true_iff in X as [X J].
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&B&C&_&_&_&_&N&_).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ N
   (RobFlags.bit_at _ _ H _ B) (RobFlags.bit_at _ _ H _ C))) in X.
 apply andb_true_iff in X as [V _]. apply Z.eqb_eq in V. apply Z.eqb_eq in J.
 destruct (pins i I) as (Y&W&Expr&Live&Addr).
 pose proof (proj2 (PipelineL1Bus.eval d st (tree i) H Y)) as D. rewrite W,Expr in D.
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&[At _]&_).
 pose proof (ExLoadMux.write d st H (src (line1 i)) 86 _ At D) as Eq.
 change (StqWrite.cut (word st (id (src (line1 i)))) 85 1=1) in V.
 rewrite Eq, (PipelineL1Bus.slice d st (tree i) 85 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Live) in V.
 destruct (witness st (gs i) V) as (u&U&F&M).
 assert (Len:List.length (gs i)=8%nat).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Len in U,F. destruct (slot _ _ _ u H I U F) as [G R].
 exists u. split;[exact U|]. split;[exact G|]. split;[exact R|].
 split.
 - rewrite <-J. change (StqWrite.cut (word st (id (src (line1 i)))) 77 6=word st (packet u)).
   rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 77 6 _ H Y ltac:(lia) ltac:(lia)
    ltac:(lia) Addr) (M _)).
 - change (StqWrite.cut (word st (id (src (line1 i)))) 45 32=value st u).
   rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 45 32 _ H Y ltac:(lia) ltac:(lia)
    ltac:(lia) (path _ I)) (M _)).
Qed.
End PipelineLoadPaSource.
