From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
Module StqFastTypeQBDRead.
Import ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
Definition ps:=[5;118]%nat.
Definition left:=(Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32453 118 171) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32395 118 170) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32339 118 169) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32283 118 168) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32226 118 167) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32168 118 166) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32111 118 165) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32055 118 164) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31998 118 163) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31941 118 162) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31883 118 161) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31825 118 160) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31767 118 159) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31708 118 158) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31650 118 157) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31591 118 156) 1)))))).
Definition right:=(Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32454 5 717) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32397 5 713) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32340 5 709) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32284 5 705) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32227 5 701) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32169 5 697) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32113 5 693) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32056 5 689) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32000 5 685) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31942 5 681) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31884 5 677) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31826 5 673) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31768 5 669) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31710 5 665) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31651 5 661) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 31592 5 657) 1)))))).
Lemma proper : let f:=pages ps in ok f left && ok f right=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring_ready : drives (L 31278 121 199) 16 (VExprBinOp VBinBAnd (expr left) (expr right)).
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<16)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof. intro I. do 16 (destruct i;[reflexivity|]);lia. Qed.
Definition mask l:=nth l [(ReadZero.L 31260 0 270);(ReadZero.L 31269 156 1010);(ReadZero.L 31279 190 545)] (L 0 0 0).
Lemma row_mask l : (l<3)%nat -> atwidth (mask l) 16 /\
 drives (StqFastTypeQBDOneHot.source l) 16
  (VExprBinOp VBinBAnd (node 31278) (op (mask l))).
Proof. intro I. do 3 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Import StqFastTypeQBDSelect.
Theorem current d st l i : observed d st -> (l<3)%nat -> (i<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdIssue.ports l) i -> live st i=true.
Proof.
 intros H L0 I R0.
 pose proof (StqFastTypeQBDSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) (read_masks _ L0) R0) as T.
 unfold sel in T. cbn [fst snd] in T.
 rewrite (StqFastTypeQBDOneHot.data _ _ _ H L0),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ Y) as B.
 pose proof (wiring _ _ H _ _ _ _ _ _ wiring_ready ltac:(lia)
   (clear_bits d st 16 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) (evaluate _ _ _ H B))) as E.
 destruct (row_mask l L0) as [P V].
 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 16 ltac:(lia) _ (op (mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache StqFastTypeQBDReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eligible _ _ i H I (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=16);lia) (at_bit _ I) W))) T)).
Qed.
End StqFastTypeQBDRead.
