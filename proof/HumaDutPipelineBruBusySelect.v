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

From Huma Require Import HumaDutPipelineBruBusyReady.
From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeQBWidthOneHot HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoTree.
From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq.
Import LoadLogic.
From Huma Require Import HumaDutBus HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage.
Module PipelineBruBusySelect.
Import ReadZero MatchTree MatchExtract MatchFtqBus PipelineBruBusyReady.
Definition ps:=[23;118]%nat.
Definition left:=(Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34739 118 204) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34678 118 203) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34617 118 202) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34557 118 201) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34496 118 200) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34437 118 199) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34378 118 198) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34317 118 197) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34257 118 196) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34197 118 195) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34138 118 194) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34078 118 193) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 34017 118 192) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33957 118 191) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33897 118 190) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33838 118 189) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33779 118 188) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33719 118 187) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33660 118 186) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33600 118 185) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33540 118 184) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33479 118 183) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33418 118 182) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33357 118 181) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33295 118 180) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33233 118 179) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33172 118 178) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33109 118 177) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 33048 118 176) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32988 118 175) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32929 118 174) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32869 118 173) 1))))))).
Definition right:=(Cat (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32523 23 697) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32522 23 693) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32521 23 689) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32520 23 685) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32519 23 681) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32517 23 677) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32516 23 673) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32515 23 669) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32514 23 665) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32513 23 661) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32512 23 657) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32511 23 653) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32510 23 649) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32509 23 645) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32508 23 641) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32506 23 637) 1)))))) (Cat (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32505 23 633) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32504 23 629) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32503 23 625) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32502 23 621) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32501 23 617) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32500 23 613) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32499 23 609) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32498 23 605) 1))))) (Cat (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32497 23 601) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32495 23 597) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32494 23 593) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32493 23 589) 1)))) (Cat (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32492 23 585) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32491 23 581) 1))) (Cat (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32490 23 577) 1)) (Field 1 (NpcDeepIqLayout.full (ReadZero.L 32489 23 573) 1))))))).
Lemma proper : let f:=pages ps in ok f left && ok f right=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wiring_ready : drives (L 32524 121 201) 32 (VExprBinOp VBinBAnd (expr left) (expr right)).
Proof. vm_compute;reflexivity. Qed.
Lemma at_bit i : (i<32)%nat ->
 seek left (Z.of_nat i) 1=Some (id (ready (at_row i)),0).
Proof. intro I. do 32 (destruct i;[reflexivity|]);lia. Qed.
Definition mask l:=nth l [(L 32481 0 271);(L 32525 156 1013)] (L 0 0 0).
Definition source l:=nth l [(L 32482 123 897);(L 32526 160 86)] (L 0 0 0).
Definition inc l:=nth l [(L 32484 130 773);(L 32529 162 83)] (L 0 0 0).
Definition out l:=nth l NpcDeepIqLayout.controls (L 0 0 0).
Lemma gates l : (l<2)%nat -> atwidth (source l) 32 /\ atwidth (inc l) 32 /\
 drives (out l) 32 (VExprBinOp VBinBAnd (op (source l)) (op (inc l))).
Proof. intro I. do 2 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<2)%nat ->
 Bus.word st (id (out l))=Z.land (Bus.word st (id (source l))) (Bus.word st (id (inc l))).
Proof.
 intros H I. destruct (gates l I) as (F&A&B).
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
   (clear_bits d st 32 ltac:(lia) (op (source l)) (op (inc l)) _ _
    (PhysicalPc.get _ _ H _ _ _ _ F) (PhysicalPc.get _ _ H _ _ _ _ A)))).
Qed.
Lemma row_mask l : (l<2)%nat -> atwidth (mask l) 32 /\
 drives (source l) 32
  (VExprBinOp VBinBAnd (node 32524) (op (mask l))).
Proof. intro I. do 2 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Import StqFastTypeQBWidthSelect.
Lemma active d st l i : observed d st -> (l<2)%nat -> (i<32)%nat ->
 Bus.pick st 1 (NpcDeepIqLayout.take l i)=1 -> flag st (id (ready (at_row i)))=true.
Proof.
 intros H L0 I R0.
 pose proof (proj2 (Z.eqb_eq _ _) R0) as T.
 change ((bitSlice (Bus.word st (id (out l))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 rewrite Reclaim.extract in T by lia.
 rewrite (data _ _ _ H L0),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].
 destruct (proj1 (andb_true_iff _ _) proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ Y) as B.
 pose proof (wiring _ _ H _ _ _ _ _ _ wiring_ready ltac:(lia)
   (clear_bits d st 32 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) (evaluate _ _ _ H B))) as E.
 destruct (row_mask l L0) as [P V].
 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 32 ltac:(lia) _ (op (mask l)) _ _ E (PhysicalPc.get _ _ H _ _ _ _ P))) as R.
 rewrite (same _ _ _ _ _ R),!Z.land_spec in T.
 apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [T _].
 pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as U.
 change (check (WbRobMask.cache PipelineBruBusyReady.ps) (at_row i)=true) in U.
 unfold check,stage in U. rewrite !andb_true_iff in U. destruct U as [_ [_ Q]].
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ Q)))) as W.
 rewrite <- Reclaim.extract in T by lia.
 exact (eq_trans (f_equal (fun x=>x=?1)
  (eq_sym (MatchExtract.full d st left (Z.of_nat i) 1 _ H A ltac:(lia) ltac:(lia)
    ltac:(change (Z.of_nat i+1<=32);lia) (at_bit _ I) W))) T).
Qed.
End PipelineBruBusySelect.
