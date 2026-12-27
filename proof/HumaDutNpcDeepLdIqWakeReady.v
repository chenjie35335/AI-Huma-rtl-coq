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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutReclaim HumaDutCsrIrq.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowReady HumaDutMatchFtqLogic.
From Huma Require Import HumaDutCsrPathRowRead HumaDutCsrIrq HumaDutReadRoute HumaDutNpcDeepLdIqWakePins.
Module NpcDeepLdIqWakeReady.
Import CsrPathRowRead LoadLogic.
Import ReadZero MatchTree MatchExtract MatchFtqBus CsrPathRowReady.
Theorem current d st l i : observed d st -> (l<6)%nat -> (i<64)%nat ->
 pick st 1 (GprIqLayout.take l i)=1 -> flag st (id (ready (at_row i)))=true.
Proof.
 intros H J I T. apply Z.eqb_eq in T.
 
 change ((bitSlice (word st (id (GprIqOneHot.out l))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 rewrite Reclaim.extract,(GprIqOneHot.data _ _ _ H J),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ (proj1 (forallb_forall _ _) Y l (proj2 (in_seq 6 0 l) ltac:(lia)))) as B.
 destruct (row_mask l J) as [P [V D]].
 pose proof (evaluate _ _ _ H B) as E1.
 assert (W1:width_of_tree (right l)=64) by (do 6 (destruct l;[reflexivity|]);lia).
 rewrite W1 in E1.
 pose proof (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
   (clear_bits d st 64 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) E1)) as E.

 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 64 ltac:(lia) _ (op (CsrPathRowRead.mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache CsrPathRowReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=64);lia) (at_bit _ I) W))) T).
Qed.

Theorem eligible d st i b : observed d st -> (i<64)%nat ->
 flag st (id (ready (at_row i)))=true -> flag st (id (NpcDeepLdIqWakePins.cond b i))=true.
Proof.
 intros H I. pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as T.
 change (check (WbRobMask.cache ps) (at_row i)=true) in T.
 unfold check,stage in T. rewrite !andb_true_iff in T. destruct T as (((V & [C0 R0]) & [C1 R1]) & [C2 R2]).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R0)
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ V))
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C0))) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R1) A
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C1))) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R2) B
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C2))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. intros [[[_ X] Y] _]. destruct b;assumption.
Qed.
End NpcDeepLdIqWakeReady.
