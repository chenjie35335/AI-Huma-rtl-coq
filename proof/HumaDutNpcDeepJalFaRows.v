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

From Huma Require Import HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchDecodeBus.
Import MatchFront.
From Huma Require Import HumaDutFaCount.
Import FaCount MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaPointers HumaDutNpcDeepJalFaOrigin HumaDutFifoOrder.
Import NpcDeepJalFaPointers.
From Huma Require Import HumaDutNpcDeepJalFaShape HumaDutPtabBound.
Import NpcDeepJalFaShape.
Module NpcDeepJalFaRows.
Section Queue.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Let at_j:=cycle s.
Definition here j i:=NpcDeepJalFaOrigin.stored s j ((rp (at_j j)+i) mod 16).
Definition row:=FifoOrder.row 16 (fun j=>rp (at_j j)) (fun j=>size (at_j j)) (NpcDeepJalFaOrigin.stored s).
Definition item:=FifoOrder.item 16 (fun j=>rp (at_j j)) (fun j=>size (at_j j)) (NpcDeepJalFaOrigin.stored s)
  (fun j=>push (at_j j)).
Lemma move_row j i:
 DutTrace.legal init env s (S j) -> (0<j)%nat -> 0<=i<size (at_j (S j)) ->
 let h:=i+removed (at_j j) in
 (0<=h<size (at_j j) /\ here (S j) i=here j h) \/
 (h=size (at_j j) /\ push (at_j j)=true /\ here (S j) i=Some j).
Proof.
 intros L J I h. destruct (transition _ _ _ _ L) as [C [R W]].
 destruct j as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (bounds _ _ _ _ P) as N. pose proof (aligned _ _ _ _ P) as A.
 pose proof (numbers d (at_j (S j)) H N) as (U&V&M).
 set (a:=S j) in *. change (0<=i<size (cycle s (S a))) in I.
 rewrite C in I. destruct (powered _) eqn:B;[|lia].
 fold at_j in I,R,N,A. rewrite M in I.
 assert (Y:0<=h<size (at_j a)+Z.b2z (push (at_j a))).
 { unfold h. pose proof (PtabBound.number (drop (at_j a))). lia. }
 assert (Z:rp (at_j (S a))=(rp (at_j a)+removed (at_j a)) mod 16) by
   (rewrite R;exact (move d (at_j a) H A)).
 unfold here. rewrite Z,Z.add_mod_idemp_l by lia.
 replace (rp (at_j a)+removed (at_j a)+i) with (rp (at_j a)+h) by (unfold h;lia).
 change (NpcDeepJalFaOrigin.stored s (S a) ((rp (at_j a)+h) mod 16)) with
  (if push (at_j a) && ((rp (at_j a)+h) mod 16=?wp (at_j a)) then Some a
    else NpcDeepJalFaOrigin.stored s a ((rp (at_j a)+h) mod 16)).
 unfold shape in A.
 destruct (Z.eq_dec h (size (at_j a))) as [E|D].
 - assert (X:push (at_j a)=true) by (destruct (push _);[reflexivity|cbn in Y;lia]).
   right. rewrite E,<-A,X,Z.eqb_refl. auto.
 - pose proof (PtabBound.number (push (at_j a))) as B0.
   assert (X:((rp (at_j a)+h) mod 16=?wp (at_j a))=false).
   { apply Z.eqb_neq. rewrite A. intro Eq.
     pose proof (Z.div_mod (rp (at_j a)+h) 16 ltac:(lia)).
     pose proof (Z.div_mod (rp (at_j a)+size (at_j a)) 16 ltac:(lia)). lia. }
   rewrite X,andb_false_r. left. split;[lia|reflexivity].
Qed.
Lemma prior j i t:
 DutTrace.legal init env s (S j) -> (0<j)%nat ->
 row (S j) i t -> item j (i+removed (at_j j)) t.
Proof.
 intros L J [I D]. change (here (S j) i=Some t) in D.
 destruct (move_row _ _ L J I) as [[B M]|(B&M&E)].
 - left. split;[exact B|]. rewrite M in D. exact D.
 - right. rewrite E in D. injection D as D. exact (conj B (conj M (eq_sym D))).
Qed.
Lemma occupied j:
 DutTrace.legal init env s (S j) ->
 forall i,0<=i<size (at_j (S j)) -> exists t,(0<t<S j)%nat /\ push (at_j t)=true /\ here (S j) i=Some t.
Proof.
 induction j as [|j IH];intros L i I.
 - change (0<=i<size (cycle s 1)) in I. rewrite (proj1 (transition _ _ _ _ L)),(MatchPipeEdge.begin_reset _ _ _ _ L) in I. lia.
 - destruct (move_row _ _ L ltac:(lia) I) as [[B M]|(B&M&E)].
   + destruct (IH (DutEdge.previous _ _ _ _ L) _ B) as (t&T&Y&Q).
     exists t. split;[lia|]. exact (conj Y (eq_trans M Q)).
   + exists (S j). split;[lia|auto].
Qed.
End Queue.
End NpcDeepJalFaRows.
