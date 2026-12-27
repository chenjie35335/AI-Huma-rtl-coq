From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQBDTag.

From Huma Require Import HumaDutStqFastTypeQBWakeDemand HumaDutStqFastTypeQBWakeOlder.
Module StqFastTypeQBWakeConflict.
Import StqFastTypeQBWakeDemand StqFastTypeQBWakeOlder.
Lemma fire d st a x m :
 observed d st -> atwidth a 7 -> wired a x -> has x m=true ->
 flag st (id (dest m))=true -> word st (id a)=word st (id (dst m)) ->
 flag st (id (root x))=true.
Proof.
 intros H A. induction x as [k c n|k l IH r IR];cbn [wired has root].
 - intros (B&D&C&F) N G U. apply Nat.eqb_eq in N;subst n.
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F (tap_bit _ _ H _ _ _ B) (same _ _ _ _ _ H A D C U)) as V.
   now rewrite (ReadRoute.bit_value _ _ _ _ V),G.
 - intros (B&C&D) P G U.
   pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B (tap_bit _ _ H _ _ _ (sized _ _ C)) (tap_bit _ _ H _ _ _ (sized _ _ D))) as V.
   rewrite (ReadRoute.bit_value _ _ _ _ V),orb_true_iff. apply orb_true_iff in P. destruct P;[left;apply IH|right;apply IR];assumption.
Qed.
Theorem collision d st b m :
 observed d st -> (m<b<8)%nat -> old st (entry b)=false ->
 flag st (id (dest m))=true ->
 word st (StqFastTypeQBDTag.operand b)<>word st (235505+35*Z.of_nat m).
Proof.
 intros H I O G V. destruct (pins b (proj2 I)) as (_&_&E&_&_&A&_).
 destruct (checked b ltac:(lia)) as [X Y].
 assert (W:id (dst m)=235505+35*Z.of_nat m) by (do 7 (destruct m;[reflexivity|]);lia).
 rewrite <-W,<-E in V. unfold old in O. rewrite Y,(fire _ _ _ _ _ H A X (included _ _ I) G V) in O. discriminate.
Qed.
End StqFastTypeQBWakeConflict.
