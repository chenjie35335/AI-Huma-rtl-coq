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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchDecodeBus.
Import MatchFront.
From Huma Require Import HumaDutFaCount HumaDutFaSafe HumaDutFaFlow.
Import FaCount MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin.
Import NpcDeepJalFaPointers.
From Huma Require Import HumaDutNpcDeepJalFaShape.
Import NpcDeepJalFaShape.
From Huma Require Import HumaDutNpcDeepJalFaRows HumaDutNpcDeepJalFaOrder.
Import NpcDeepJalFaRows.
Module NpcDeepJalFaLife.
Definition retained env s j i t :=
 (0<t<j)%nat /\ push (cycle s t)=true /\ powered (env t)=true /\
 (forall k,(t<k<j)%nat -> powered (env k)=true /\ PtabCount.clear (cycle s k)=false) /\
 (S t=j -> i+1=size (cycle s j)) /\ (S t<j -> drop (cycle s (S t))=false)%nat.
Lemma row_live init env s j :
 DutTrace.legal init env s j -> forall i t,row s j i t -> retained env s j i t \/ j=0%nat.
Proof.
 induction j as [|j IH];intros L i t Y;[now right|left].
 destruct Y as [I V]. change (0<=i<size (cycle s (S j))) in I.
 change (here s (S j) i=Some t) in V.
 pose proof (proj1 (transition _ _ _ _ L)) as C.
 destruct (powered (env j)) eqn:E;[|lia].
 assert (J:(0<j)%nat) by (destruct j;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in E;discriminate|lia]).
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (N:0<=size (cycle s j)<16) by (destruct j;[lia|exact (bounds _ _ _ _ P)]).
 destruct (numbers d _ H N) as (U&M&W).
 change (count (cycle s j)=size (cycle s j)+Z.b2z (push (cycle s j))-removed (cycle s j)-Z.b2z (drop (cycle s j))) in W.
 rewrite W in C.
 destruct (move_row _ _ _ _ _ L J I) as [[B D]|(B&D&A)].
 - rewrite D in V. destruct (IH P _ t (conj B V)) as [(Q&G&R&F&T&Z)|K];[|lia].
   assert (X:PtabCount.clear (cycle s j)=false).
   { unfold removed in B. destruct (PtabCount.clear _);[lia|reflexivity]. }
   split;[lia|]. split;[exact G|]. split;[exact R|]. split.
   + intros k K. destruct (Nat.eq_dec k j) as [->|D0];[auto|apply F;lia].
   + split;[lia|]. intros _. destruct (Nat.eq_dec (S t) j) as [Y|Y];[|apply Z;lia].
     specialize (T Y). rewrite Y. destruct (drop (cycle s j)) eqn:Drop;[|reflexivity].
     rewrite (no_replace d (cycle s j) H Drop) in C. cbn [Z.b2z] in C. lia.
 - rewrite A in V. injection V as <-.
   assert (Z:drop (cycle s j)=false) by (destruct (drop _) eqn:T;[rewrite (no_replace d (cycle s j) H T) in D;discriminate|reflexivity]).
   split;[lia|]. split;[exact D|]. split;[exact E|].
   rewrite D,Z in C. cbn [Z.b2z] in C. split;[intros;lia|]. split;lia.
Qed.
Theorem survives init env s a t:
 DutTrace.legal init env s a -> (0<a)%nat -> take (cycle s a)=true -> NpcDeepJalFaOrigin.source s a=Some t ->
 (0<t<a)%nat /\ push (cycle s t)=true /\ powered (env t)=true /\
 (forall k,(t<k<a)%nat -> powered (env k)=true /\ PtabCount.clear (cycle s k)=false) /\
 PtabCount.clear (cycle s a)=false /\ drop (cycle s (S t))=false.
Proof.
 intros L A T X. destruct (NpcDeepJalFaOrder.occupied _ _ _ _ L A T) as [B R].
 assert (Y:row s a 0 t).
 { split;[change (0<=0<size (cycle s a));lia|]. unfold here.
   rewrite Z.add_0_r,(Z.mod_small _ _ R). exact X. }
 destruct (row_live _ _ _ _ L _ _ Y) as [(Q&G&E&F&J&D)|N];[|lia].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (proj1 (FaFlow.pop d (cycle s a) H T)))) as C.
 split;[exact Q|]. split;[exact G|]. split;[exact E|]. split;[exact F|]. split;[exact C|].
 destruct (Nat.eq_dec (S t) a) as [U|N];[|apply D;lia].
 specialize (J U). rewrite U. pose proof (FaSafe.bound d (cycle s a) H C) as Z.
 rewrite T in Z. destruct (drop (cycle s a));[|reflexivity]. change (1+1<=size (cycle s a)) in Z. rewrite <-J in Z. lia.
Qed.
End NpcDeepJalFaLife.
