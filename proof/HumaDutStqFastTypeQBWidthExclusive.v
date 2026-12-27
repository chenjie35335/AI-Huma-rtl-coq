From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutPc HumaDutArb.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutArbGate HumaDutMatchFtqLogic HumaDutMatchFtqEdge.

From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeAmoWrite HumaDutStqFastTypeAmoTree.
Module StqFastTypeQBWidthExclusive.
Import MatchFtqBus.
Definition free j:=nth j [(ReadZero.L 27529 517 1074);(ReadZero.L 27508 528 121);(ReadZero.L 27515 551 253);(ReadZero.L 27521 577 505)] (L 0 0 0).
Definition mask j:=nth j [(ReadZero.L 27504 521 627);(ReadZero.L 27511 535 465);(ReadZero.L 27517 568 509);(ReadZero.L 27523 585 137)] (L 0 0 0).
Definition chosen j:=nth j [(ReadZero.L 27505 523 489);(ReadZero.L 27512 538 280);(ReadZero.L 27518 570 626);(ReadZero.L 27524 618 5)] (L 0 0 0).
Definition valid j:=nth j [(ReadZero.L 224332 464 603);(ReadZero.L 224366 464 604);(ReadZero.L 224399 464 605);(ReadZero.L 224434 464 606)] (L 0 0 0).
Definition inv j:=nth j [(ReadZero.L 27507 526 256);(ReadZero.L 27514 541 197);(ReadZero.L 27520 575 304)] (L 0 0 0).
Definition pin:=StqFastTypeQBWidthSelect.write.
Definition at_link a w:=located (ReadZero.page a) (idx a) (id a) w.
Definition drives a e:=row_at cells (ReadZero.page a) (idx a)=Some (assignment (id a) 64 e).
Definition op a:=node (id a).
Definition amp a b:=VExprBinOp VBinBAnd (op a) (op b).
Definition spread v:=Arb.double 32 (Arb.fill (op v)).
Definition port j:=at_link (free j) 64 /\ at_link (mask j) 64 /\ at_link (valid j) 1 /\
 drives (chosen j) (amp (free j) (mask j)) /\
 drives (pin j) (VExprBinOp VBinBAnd (op (chosen j)) (spread (valid j))).
Definition step j:=drives (inv j) (VExprUniOp VUniNeg (RV.resize 64 (op (pin j)))) /\
 drives (free (S j)) (amp (free j) (inv j)).
Lemma ports j : (j<4)%nat -> port j.
Proof. intro J. do 4 (destruct j;[vm_compute;repeat split|]);lia. Qed.
Lemma steps j : (j<3)%nat -> step j.
Proof. intro J. do 3 (destruct j;[vm_compute;repeat split|]);lia. Qed.
Section Selection.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Local Notation G:=(good d st 64).
Lemma get a : at_link a 64 -> G (op a) (val a).
Proof. intro L. exact (PhysicalPc.get _ _ H _ _ _ _ L). Qed.
Lemma and_gate a b c x y :
 drives c (amp a b) -> G (op a) x -> G (op b) y ->
 G (op c) (Z.land x y).
Proof. intros C A B. exact (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
 (clear_bits _ _ 64 ltac:(lia) _ _ _ _ A B)). Qed.
Definition bits a:=if flag st (id a) then 2^64-1 else 0.
Lemma sent j : (j<4)%nat ->
 G (op (pin j)) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j))).
Proof.
 intro J. destruct (ports j J) as (F & M & V & A & B).
 pose proof (and_gate _ _ _ _ _ A (get _ F) (get _ M)) as X.
 pose proof (ArbGate.expand d st (op (valid j)) _ (tap_bit _ _ H _ _ _ V)) as Z0.
 pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) Z0 Z0) as Y.
 assert (Q:G (spread (valid j)) (bits (valid j))).
 { 
   unfold bits. destruct (flag st (id (valid j)));split;try lia;exact Y. }
 exact (wiring _ _ H _ _ _ _ _ _ B ltac:(lia) (clear_bits _ _ 64 ltac:(lia) _ _ _ _ X Q)).
Qed.
Lemma next j : (j<3)%nat ->
 val (free (S j))=Z.land (val (free j)) (2^64-1-val (pin j)).
Proof.
 intro J. destruct (steps j J) as [A B]. pose proof (sent j ltac:(lia)) as V.
 pose proof (same _ _ _ _ _ V) as E. unfold val at 3. rewrite E.
 destruct V as [W X].
 assert (T:G (RV.resize 64 (op (pin j))) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j)))).
 { split;[exact W|]. exact (Pack.resize_same d st 64 _ _ ltac:(lia) W X). }
 pose proof (wiring _ _ H _ _ _ _ _ _ A ltac:(lia) (invert d st 64 _ _ T)) as R.
 exact (same _ _ _ _ _ (and_gate _ _ _ _ _ B (get _ (proj1 (ports j ltac:(lia)))) R)).
Qed.
Definition marked a i:=Z.testbit (val a) (Z.of_nat i).
Lemma before j i : (j<4)%nat -> marked (pin j) i=true -> marked (free j) i=true.
Proof.
 intro J. unfold marked,val. rewrite (same _ _ _ _ _ (sent j J)),!Z.land_spec.
 intros E. apply andb_true_iff in E as [E _]. exact (proj1 (proj1 (andb_true_iff _ _) E)).
Qed.
Lemma after j i : (j<3)%nat -> (i<64)%nat ->
 marked (free (S j)) i=marked (free j) i && negb (marked (pin j) i).
Proof.
 intros J I. unfold marked. rewrite next,Z.land_spec,MatchFtqEdge.invert_bit by lia. reflexivity.
Qed.
Lemma exclude p q i : (i<64)%nat -> (p<q<4)%nat ->
 marked (pin p) i=true -> marked (free q) i=false.
Proof.
 intros I B A. induction q as [|q IH];[lia|]. rewrite after by lia.
 destruct (Nat.eq_dec q p) as [->|N].
 - rewrite A,andb_false_r. reflexivity.
 - rewrite IH by lia. reflexivity.
Qed.

Lemma selected i p : (i<64)%nat -> (p<4)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) p -> marked (pin p) i=true.
Proof.
 intros I P S. exact (StqFastTypeQBWidthSelect.selected st (StqFastTypeQBWidthSelect.put i) _ p
   ltac:(apply Nat2Z.is_nonneg) (StqFastTypeQBWidthSelect.write_masks _ I) S).
Qed.
Theorem unique i p q : (i<64)%nat -> (p<4)%nat -> (q<4)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) p ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) q -> p=q.
Proof.
 intros I P Q A B. pose proof (selected _ _ I P A) as X. pose proof (selected _ _ I Q B) as Y.
 destruct (Nat.lt_trichotomy p q) as [T|[T|T]];[|exact T|].
 - pose proof (exclude p q i I ltac:(lia) X). pose proof (before q i Q Y). congruence.
 - pose proof (exclude q p i I ltac:(lia) Y). pose proof (before p i P X). congruence.
Qed.
End Selection.
End StqFastTypeQBWidthExclusive.
