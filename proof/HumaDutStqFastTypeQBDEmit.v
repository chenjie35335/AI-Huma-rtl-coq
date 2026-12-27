From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBStdTree
 HumaDutStqFastTypeQBStdIssue HumaDutStqDataStage HumaDutStqDataSelect HumaDutStqDataIssue
 HumaDutStqFastTypeQBStdNormal.
From Huma Require Import HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqDataSelect
 HumaDutStqFastTypeQBStdNormal.
From Huma Require Import HumaDutStqFastTypeQBDExclusive.
Module StqFastTypeQBDEmit.
Import ReadZero MatchFtqBus StqFastTypeQBDSelect.
Definition picks:=issue.
Definition grant l:=nth l [(ReadZero.L 31340 504 474);(ReadZero.L 31398 504 475);(ReadZero.L 31454 504 476)] (L 0 0 0).
Definition granted l:=nth l [(ReadZero.L 31342 505 315);(ReadZero.L 31399 505 349);(ReadZero.L 31455 505 383)] (L 0 0 0).
Lemma mask l : (l<3)%nat -> drives (granted l) 16 (VExprBinOp VBinBAnd (op (picks l)) (StqFastTypeQBDExclusive.fill (op (grant l)))).
Proof. do 3 (destruct l;[vm_compute;reflexivity|]);lia. Qed.
Section Rule.
Variables d st:State.
Hypothesis H:observed d st.
Lemma down a b c : drives a 1 (VExprBinOp VBinLAnd (op b) (op c)) -> atwidth b 1 -> atwidth c 1 ->
 flag st (id a)=true -> flag st (id b)=true /\ flag st (id c)=true.
Proof.
 intros A B C. rewrite <- andb_true_iff, (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ A
  (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ C))). auto.
Qed.
Lemma given p : StqDataIssue.supported p -> StqWrite.flag_of st (StqDataStage.advance (StqDataSelect.lane p))=true ->
 flag st (id (grant (StqFastTypeQBStdNormal.index p)))=true.
Proof.
 intros [<-|[<-|[<-|[]]]] E.
 - pose proof (proj1 (down (ReadZero.L 53090 510 971) (ReadZero.L 53088 508 316) (ReadZero.L 53089 250 191) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53088 508 316) (ReadZero.L 53083 505 316) (ReadZero.L 53087 267 594) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53083 505 316) (ReadZero.L 53168 288 67) (ReadZero.L 31340 504 474) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.
 - pose proof (proj1 (down (ReadZero.L 53111 510 1005) (ReadZero.L 53109 508 350) (ReadZero.L 53110 269 548) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53109 508 350) (ReadZero.L 53104 505 350) (ReadZero.L 53108 278 631) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53104 505 350) (ReadZero.L 53168 288 67) (ReadZero.L 31398 504 475) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.
 - pose proof (proj1 (down (ReadZero.L 53132 510 1038) (ReadZero.L 53130 508 383) (ReadZero.L 53131 287 82) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E)) as E1.
   pose proof (proj1 (down (ReadZero.L 53130 508 383) (ReadZero.L 53125 505 384) (ReadZero.L 53129 296 58) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E1)) as E2.
   pose proof (proj2 (down (ReadZero.L 53125 505 384) (ReadZero.L 53168 288 67) (ReadZero.L 31454 504 476) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) E2)) as E3.
   exact E3.

Qed.
Definition bits l:=if flag st (id (grant l)) then 2^16-1 else 0.
Definition value_mask l:=Z.land (word st (id (picks l))) (bits l).
Lemma channel l : (l<3)%nat -> good d st 16 (op (granted l)) (value_mask l).
Proof.
 intro L0. pose proof (mask l L0) as T.
 assert (A:atwidth (picks l) 16 /\ atwidth (grant l) 1) by (do 3 (destruct l;[vm_compute;auto|]);lia).
 pose proof (StqFastTypeQBDExclusive.expand d st (op (grant l)) _ (tap_bit _ _ H _ _ _ (proj2 A))) as Y.
 assert (Q:good d st 16 (StqFastTypeQBDExclusive.fill (op (grant l))) (bits l)).
 { unfold bits. destruct (flag st (id (grant l)));split;try lia;exact Y. }
 exact (wiring _ _ H _ _ _ _ _ _ T ltac:(lia) (clear_bits d st 16 ltac:(lia) (op (picks l)) _ _ _
   (PhysicalPc.get _ _ H _ _ _ _ (proj1 A)) Q)).
Qed.
Lemma fired p i : StqDataIssue.supported p -> StqWrite.flag_of st (StqDataStage.advance (StqDataSelect.lane p))=true -> (i<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdIssue.ports (StqFastTypeQBStdNormal.index p)) i ->
 Z.testbit (word st 31457) (Z.of_nat i)=true.
Proof.
 intros P E I R. set (l:=StqFastTypeQBStdNormal.index p) in *.
 assert (L0:(l<3)%nat) by exact (proj1 (StqFastTypeQBStdNormal.wires _ P)).
 assert (A:drives (L 31456 508 349) 16 (VExprBinOp VBinBOr (op (granted 0%nat)) (op (granted 1%nat)))) by (vm_compute;reflexivity).
 assert (B:drives (L 31457 510 1004) 16 (VExprBinOp VBinBOr (node 31456) (op (granted 2%nat)))) by (vm_compute;reflexivity).
 pose proof (wiring _ _ H _ _ _ _ _ _ A ltac:(lia)
    (set_bits _ _ 16 ltac:(lia) _ _ _ _ (channel 0%nat ltac:(lia)) (channel 1%nat ltac:(lia)))) as X.
 pose proof (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ B ltac:(lia)
    (set_bits _ _ 16 ltac:(lia) _ _ _ _ X (channel 2%nat ltac:(lia))))) as Y.
 pose proof (StqFastTypeQBDSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) (read_masks _ L0) R) as T.
 assert (U:Z.testbit (value_mask l) (Z.of_nat i)=true).
 { unfold value_mask,bits. rewrite (given _ P E : flag st (id (grant l))=true),Z.land_spec,(T : Z.testbit (word st (id (picks l))) (Z.of_nat i)=true),andb_true_l.
   change (Z.testbit (Z.ones 16) (Z.of_nat i)=true). apply Z.ones_spec_low;lia. }
 change (Z.testbit (word st (id (L 31457 510 1004))) (Z.of_nat i)=true).
 rewrite Y,!Z.lor_spec,!orb_true_iff. do 3 (destruct l;[tauto|]);lia.
Qed.
End Rule.
End StqFastTypeQBDEmit.
