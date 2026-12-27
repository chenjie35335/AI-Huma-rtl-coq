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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineL1Slots.

From Huma Require Import HumaDutPipelineL1Rank.
Module PipelineL1Unique.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs PipelineL1Slots PipelineL1Rank.
Lemma witness st xs f:
 choose st xs (fun _=>1)=1 ->
 exists j,(j<List.length xs)%nat /\ flag st (id (nth (List.length xs-1-j) xs blank))=true /\
 choose st xs f=f j.
Proof.
 induction xs as [|x xs IH];[discriminate|]. cbn [choose List.length]. destruct (flag st (id x)) eqn:F.
 - intro. exists (List.length xs). split;[lia|]. replace (S (List.length xs)-1-List.length xs)%nat with O by lia.
   exact (conj F eq_refl).
 - intro X. destruct (IH X) as (j&J&H&D). exists j. split;[lia|].
   replace (S (List.length xs)-1-j)%nat with (S (List.length xs-1-j)) by lia. exact (conj H D).
Qed.
Lemma source init env s j i : DutTrace.legal init env s (S j) ->
 (14<=i<18)%nat -> valid (fst(s(S j))) i=true ->
 let st:=fst(s j) in exists u,(u<8)%nat /\ pick st 1 (active u)=1 /\ order st u=Z.of_nat i-14 /\
 address (fst(s(S j))) i=word st (packet u).
Proof.
 intros L I A st. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (NpcDeepLdIqLsuPairs.live _ _ _ _ _ L I) in A. apply andb_true_iff in A as [V _]. apply Z.eqb_eq in V.
 destruct (pins i I) as (Y&W&Expr&Live&Addr).
 pose proof (proj2 (PipelineL1Bus.eval d st (tree i) H Y)) as D. rewrite W,Expr in D.
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&[At _]&_).
 pose proof (ExLoadMux.write d st H (src (line1 i)) 86 _ At D) as Eq.
 change (StqWrite.cut (word st (id (src (line1 i)))) 85 1=1) in V.
 rewrite Eq, (PipelineL1Bus.slice d st (tree i) 85 1 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Live) in V.
 destruct (witness st (gs i) (fun u=>word st (packet u)) V) as (u&U&F&M).
 assert (Len:List.length (gs i)=8%nat).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite Len in U,F. destruct (slot _ _ _ u H I U F) as [G R].
 exists u. split;[exact U|]. split;[exact G|]. split;[exact R|].
 unfold address. rewrite (proj1 (registers _ _ _ _ _ L I)).
 change (StqWrite.cut (word st (id (src (line1 i)))) 77 6=word st (packet u)).
 rewrite Eq. exact (eq_trans (PipelineL1Bus.slice d st (tree i) 77 6 _ H Y ltac:(lia) ltac:(lia) ltac:(lia) Addr) M).
Qed.
Definition ag st i:=StqWrite.cut (word st 129310) (Z.of_nat i) 1=1.
Definition replay st i:=flag st (95852+4*Z.of_nat i)=true.
Definition at_ag st i:=word st (236313+29*Z.of_nat i).
Definition at_rp st i:=word st (247225+Z.of_nat i).
Definition separate st:=forall i l,(i<4)%nat -> (l<4)%nat -> i<>l -> ag st i -> ag st l -> at_ag st i<>at_ag st l.
Definition distinct st:=forall i l,(i<4)%nat -> (l<4)%nat -> i<>l -> replay st i -> replay st l -> at_rp st i<>at_rp st l.
Definition cross st:=forall i l,(i<4)%nat -> (l<4)%nat -> ag st i -> replay st l -> at_ag st i<>at_rp st l.
Lemma agu st i:(i<4)%nat -> pick st 1 (active i)=1 -> ag st i /\ word st (packet i)=at_ag st i.
Proof. intros I X;unfold active in X;rewrite (proj2 (Nat.ltb_lt _ _) I) in X;split;[exact X|unfold packet;rewrite (proj2 (Nat.ltb_lt _ _) I);reflexivity]. Qed.
Lemma rp st i:(4<=i<8)%nat -> pick st 1 (active i)=1 -> replay st (i-4)%nat /\ word st (packet i)=at_rp st (i-4)%nat.
Proof.
 intros I X. assert (i=4%nat \/ i=5%nat \/ i=6%nat \/ i=7%nat) as [->|[->|[->| ->]]] by lia;
 (split;[apply Z.eqb_eq;exact X|reflexivity]).
Qed.
Theorem unique init env s j i : DutTrace.legal init env s (S j) ->
 (14<=i<18)%nat -> valid (fst(s(S j))) i=true -> let st:=fst(s j) in
 separate st -> distinct st -> cross st -> ~duplicate (fst(s(S j))) i.
Proof.
 intros L I V st A R C (l&U&Ne&Z&Eq).
 destruct (source _ _ _ _ i L I V) as (p&P&B&M&X).
 destruct (source _ _ _ _ l L U Z) as (q&Q&D&N&Y).
 assert (p<>q) by (intro;subst q;lia).
 rewrite X,Y in Eq. fold st in Eq.
 destruct (lt_dec p 4),(lt_dec q 4).
 - destruct (agu st p ltac:(lia) B), (agu st q ltac:(lia) D). apply (A p q);try lia;try assumption;congruence.
 - destruct (agu st p ltac:(lia) B), (rp st q ltac:(lia) D). apply (C p (q-4)%nat);try lia;try assumption;congruence.
 - destruct (rp st p ltac:(lia) B), (agu st q ltac:(lia) D). apply (C q (p-4)%nat);try lia;try assumption;congruence.
 - destruct (rp st p ltac:(lia) B), (rp st q ltac:(lia) D). apply (R (p-4)%nat (q-4)%nat);try lia;try assumption;congruence.
Qed.
End PipelineL1Unique.
