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

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStq.

Import Stq.

From Huma Require Import HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBClear.

From Huma Require Import HumaDutStqFastTypeQBTrace.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutPclenFifoBus.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBStdSlots
 HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.

From Huma Require Import HumaDutStqFastTypeQBDMaskStep HumaDutStqFastTypeQBDGate
 HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBTrace
 HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdTree
 HumaDutPclenFifoBus.
Module StqFastTypeQBDMarked.

Import StqFastTypeQBDMaskStep StqFastTypeQBStdSlots StqFastTypeQBStdTree StqFastTypeQBDHistory.
Module B := StqFastTypeQBStdBus.
Lemma location k : (k<8)%nat -> exists t,B.field (compact k) 38 32=Some (Some t) /\
 Bus.offset t=None /\ Bus.key t=Stq.id (StqFastTypeQBMatrix.source k).
Proof. do 8 (destruct k;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.
Local Opaque compact.
Lemma injected d st k r :
 observed d st -> (k<8)%nat -> 0<=r<32 ->
 StqFastTypeQBDispatch.dep st k r=true -> StqFastTypeQBClear.cleared st r=false ->
 data st (compact k) (38+r).
Proof.
 intros H K R D C. destruct (location k K) as (t&X&Y&Z).
 destruct (proj1 (lane _ K)) as [U W].
 unfold data. rewrite Z.add_comm,<- (PclenFifoBus.cut _ 38 32 _ ltac:(lia) R).
 rewrite (B.slice d st (compact k) 38 32 _ H U ltac:(lia) ltac:(lia) ltac:(lia) X).
 unfold B.read,pick. rewrite Y,Z.
 exact (eq_trans (StqFastTypeQBDispatch.chosen _ _ H k r K R)
  ltac:(rewrite D,C;reflexivity)).
Qed.
Lemma tagged start env s t j i k r :
 DutTrace.legal start env s j -> (i<16)%nat -> wrote env s j i t k ->
 0<=r<32 -> StqFastTypeQBTrace.tagged s j r (S t) k ->
 data (fst(s j)) (current i) (38+r).
Proof.
 induction j as [|j IH];intros L I W R [D C];pose proof (proj1 (earlier _ _ _ _ _ _ W)) as T;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (back _ _ _ _ _ _ W) as A.
 assert (P:MatchDecodeBus.powered (env j)=true).
 { destruct A as [[<- _]|[_ [P _]]];[exact (proj2 (earlier _ _ _ _ _ _ W))|exact P]. }
 unfold data. rewrite (StqFastTypeQBDMaskStep.edge _ _ _ _ _ _ L I R P),(C j ltac:(lia)),(taken _ _ _ _ H I R),andb_true_r.
 destruct A as [[<- U]|[X [_ [U V]]]];rewrite U.
 - destruct W as [_ [K Y]]. apply (proj2 (StqFastTypeQBDGate.written _ _ H i (38+r) I ltac:(lia))).
   exists k. exact (conj K (conj Y (injected _ _ _ _ H K R D (C (S t) ltac:(lia))))).
 - apply (IH O I V R). split;[exact D|]. intros;apply C;lia.
Qed.
End StqFastTypeQBDMarked.
