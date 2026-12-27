From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutWbRobRetained.
Import MatchFront.
From Huma Require Import HumaDutFaCount HumaDutFaFlow HumaDutFrontBalance.
Import FaCount.
From Huma Require Import HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin HumaDutFifoOrder HumaDutPipelineOrder.
Import NpcDeepJalFaPointers.
From Huma Require Import HumaDutNpcDeepJalFaShape.
Import NpcDeepJalFaShape.
From Huma Require Import HumaDutNpcDeepJalFaRows.
Module NpcDeepJalFaOrder.
Section Order.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let r j:=rp (cycle s j).
Let c j:=size (cycle s j).
Let mem:=NpcDeepJalFaOrigin.stored s.
Let put j:=push (cycle s j).
Let pop j:=take (cycle s j).
Let observe:=FifoOrder.out 16 r c mem put pop.
Let ordered0:=FifoOrder.ordered 16 r c mem put pop.
Theorem maintained j:DutTrace.legal init env s (S j) -> ordered0 (S j).
Proof.
 induction j as [|j IH];intro L;pose proof (DutEdge.previous _ _ _ _ L) as P.
 - pose proof (proj1 (transition _ _ _ _ L)) as C. rewrite (MatchPipeEdge.begin_reset _ _ _ _ P) in C.
   unfold ordered0,FifoOrder.ordered,FifoOrder.row,c. split;[intros i t [I _];lia|split;[intros i h t u [I _];lia|intros a t A;lia]].
 - destruct (FifoOrder.batch _ _ _ _ _ _ _ (IH P)) as (B&O&F).
   assert (D:forall i t,FifoOrder.row 16 r c mem (S (S j)) i t ->
        FifoOrder.item 16 r c mem put (S j) (i+removed (cycle s (S j))) t).
   { intros i t. exact (NpcDeepJalFaRows.prior _ _ _ _ _ _ L ltac:(lia)). }
   split.
   + intros i t T. pose proof (B _ _ (D _ _ T));lia.
   + split.
     * intros i h t u R T I. exact (O _ _ _ _ (D _ _ R) (D _ _ T) ltac:(lia)).
     * intros a t A T. destruct (Nat.eq_dec a (S j)) as [->|N].
       -- split;[exact (B _ _ (proj2 T))|]. intros i u R.
          apply (O _ _ _ _ (proj2 T) (D _ _ R)).
          pose proof (proj1 R) as Rs. destruct (Frame.at_edge _ _ _ _ P) as [d H].
          pose proof (proj1 (proj1 (proj1 (FaFlow.pop d (cycle s (S j)) H (proj1 T))))) as C.
          unfold removed. rewrite C. pose proof (proj1 T) as T0. change (take (cycle s (S j))=true) in T0.
          rewrite T0. cbn [Z.b2z]. lia.
       -- destruct (F a t ltac:(lia) T) as [X G]. split;[exact X|].
          intros i u R. exact (G _ _ (D _ _ R)).
Qed.
Lemma occupied a : DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true ->
 0<size (cycle s a) /\ 0<=rp (cycle s a)<16.
Proof.
 intros L A T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (proj1 (proj1 (FaFlow.pop d (cycle s a) H T)))) as N.
 split;[pose proof (proj1 (FrontBalance.sizes d (cycle s a) H));lia|].
 exact (proj1 (PhysicalPc.get d (cycle s a) H 260589 4 866 26 ltac:(vm_compute;auto))).
Qed.
Theorem producer a : DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true ->
 exists t,(0<t<a)%nat /\ push (cycle s t)=true /\ NpcDeepJalFaOrigin.source s a=Some t.
Proof.
 intros L A T. destruct (occupied _ L A T) as [B R]. destruct a as [|j];[lia|].
 destruct (NpcDeepJalFaRows.occupied _ _ _ _ L 0 ltac:(lia)) as (t&J&Y&E).
 unfold NpcDeepJalFaRows.here in E. rewrite Z.add_0_r,(Z.mod_small _ _ R) in E.
 exists t. exact (conj J (conj Y E)).
Qed.
Lemma out a t:DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true ->
 NpcDeepJalFaOrigin.source s a=Some t -> observe a t.
Proof.
 intros L A T X. destruct (occupied _ L A T) as [B R].
 split;[exact T|]. left. split;[unfold c;lia|].
 unfold r. rewrite Z.add_0_r,(Z.mod_small _ _ R). exact X.
Qed.
End Order.
Definition link s v a t:=(0<a<=v)%nat /\ take (cycle s a)=true /\ NpcDeepJalFaOrigin.source s a=Some t.
Theorem ordered init env s v: DutTrace.legal init env s v -> PipelineOrder.ordered (link s v).
Proof.
 intros L a b t u A (P&T&X) (Q&U&Y).
 pose proof (out _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L (proj2 P)) (proj1 P) T X) as O.
 pose proof (WbRobRetained.prefix _ _ _ _ b L (proj2 Q)) as G.
 pose proof (out _ _ _ _ _ G (proj1 Q) U Y) as R.
 destruct b as [|b];[lia|].
 exact (proj2 (proj2 (proj2 (FifoOrder.batch _ _ _ _ _ _ _ (maintained _ _ _ _ G))) a t ltac:(lia) O) _ _ (proj2 R)).
Qed.
End NpcDeepJalFaOrder.
