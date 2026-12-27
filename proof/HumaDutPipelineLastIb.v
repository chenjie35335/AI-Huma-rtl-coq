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

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.
Import ReadZero.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutMatchFront HumaDutMatchExtract HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront.

From Huma Require Import HumaDutMatchPipe HumaDutMatchPipeEdge.
Import ExMulMask.

From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue.
Module PipelineLastIb.
Import NpcDeepJalIbQueue.
Definition row st i:=regval st i 1 1.
Definition send st i:=StqWrite.cut (word st (port i)) 0 1.
Definition issued st i:=StqWrite.cut (word st (queue_key i)) 0 1.
Lemma fields:forallb (fun n => NpcDeepJalIbArray.field_at (Z.of_nat n) 0 1 1) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins:(let f:=WbRobMask.cache NpcDeepJalIbLayout.pages in forallb (fun i=>ff f i 1 1 0) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fetched st q : 0<=q<64 ->
 StqWrite.cut (NpcDeepJalIbArray.item st q) 0 1=row st (Z.to_nat q).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as F.
 cbv beta in F. rewrite Z2Nat.id in F by lia.
 unfold row,regval,base. rewrite Z2Nat.id by lia.
 rewrite (StqWrite.cut_zero (word st _) 1) by lia.
 exact (NpcDeepJalIbArray.field_value st q 0 1 1 1 Q F ltac:(lia) ltac:(lia)).
Qed.
Lemma hold st i:StqWrite.cut (ExMulMask.data st (stored i)) 0 1=row st i.
Proof.
 unfold stored,tap_at,MatchPipe.projection,MatchExtract.cut,row,regval.
 cbn [ExMulMask.data width pick offset key].
 repeat (rewrite StqWrite.cut_split by lia; repeat match goal with |- context [if ?x then _ else _] => let v:=eval vm_compute in x in change x with v; cbn iota end).
 reflexivity.
Qed.
Theorem step init env s j i: DutTrace.legal init env s (S j) -> (i<64)%nat ->
 row (cycle s (S j)) i=if writes (cycle s j) i then
 StqWrite.cut (word (cycle s j) (port i)) 0 1 else row (cycle s j) i.
Proof.
 intros L I. destruct (NpcDeepJalIbBank.connected _ I) as (D&E&A&V&X&Y&Z).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (C:forall a w o,wired i a w o -> regval (cycle s (S j)) i a w=
   StqWrite.cut (word (cycle s j) (id (latch i))) o w).
 { intros a w o K. exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ H U K ltac:(lia)). }
 pose proof (proj1 (forallb_forall _ _) pins _ (proj2 (in_seq 64 0 i) ltac:(lia))) as F.
 unfold row at 1. rewrite (C _ _ _ (bank i 1 1 0 ltac:(lia) ltac:(lia) ltac:(lia) D F)).
 change (StqWrite.cut (word (cycle s j) (id (latch i))) 0 1=if writes (cycle s j) i then StqWrite.cut (word (cycle s j) (port i)) 0 1 else row (cycle s j) i).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e P].
 pose proof (MatchFtqBus.same _ _ _ _ _ (mux _ _ P _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
   (tap_bit e (cycle s j) P _ _ _ E) (PhysicalPc.get _ _ P _ _ _ _ A)
   (ExMulMask.payload _ _ P _ V))) as M.
 unfold writes,cycle. rewrite M. destruct (flag _ _);[reflexivity|apply hold].
Qed.
Lemma issue d st i: observed d st -> routed d st -> (i<8)%nat ->
 (position st i<64)%nat /\ issued st i=if bypass st then send st (64+i)%nat else row st (position st i).
Proof.
 intros H R I. destruct (connected i I) as (T&A&B).
 destruct (NpcDeepJalIbRead.read _ _ H _ R I) as [Q Y].
 pose proof (factor _ _ (queue_key i) (port (64+i)%nat) (NpcDeepJalIbRead.source i)
   391 (825+i) (ReadZero.page (top (route (64+i)%nat))) (idx (top (route (64+i)%nat))) 109 (938+i) H T A B) as W.
 unfold position. split;[lia|]. unfold issued,bypass. rewrite W,Y.
 destruct (flag _ _);[reflexivity|exact (fetched _ _ Q)].
Qed.
Lemma history init env s j i h : DutTrace.legal init env s j -> (i<64)%nat ->
 last s j i=Some h -> (h<j)%nat /\ row (cycle s j) i=send (cycle s h) i.
Proof.
 induction j as [|j IH];[intros _ _ X;discriminate|].
 intros L I. cbn [last]. rewrite (step _ _ _ _ _ L I).
 destruct (writes _ _).
 - intro X. inversion X;subst. split;[lia|reflexivity].
 - intro X. destruct (IH (DutEdge.previous _ _ _ _ L) I X);auto with arith.
Qed.
Theorem recovered init env s j i h q : DutTrace.legal init env s j -> (i<8)%nat ->
 origin s j i=Some (h,q) -> (h<=j)%nat /\ (q<72)%nat /\ issued (cycle s j) i=send (cycle s h) q.
Proof.
 intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 destruct (issue d (cycle s j) _ H R I) as [B X].
 unfold origin. cbv zeta. rewrite X. destruct (bypass _).
 - intro E. inversion E. split;[lia|split;[lia|reflexivity]].
 - destruct (last _ _ _) eqn:M;[|discriminate]. intro E. inversion E;subst.
   destruct (history _ _ _ _ _ _ L B M) as [Y Z]. split;[lia|split;[lia|exact Z]].
Qed.
End PipelineLastIb.
