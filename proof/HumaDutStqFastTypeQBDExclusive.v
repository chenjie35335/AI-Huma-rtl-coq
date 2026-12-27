From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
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

From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.

From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBStdWrite HumaDutStqFastTypeQBStdTree.
Module StqFastTypeQBDExclusive.
Import MatchFtqBus.
Definition free l:=nth l [(ReadZero.L 31535 518 38);(ReadZero.L 31515 528 122);(ReadZero.L 31521 551 254);(ReadZero.L 31528 577 506)] (L 0 0 0).
Definition mask l:=nth l [(ReadZero.L 31510 521 628);(ReadZero.L 31517 535 466);(ReadZero.L 31523 568 510);(ReadZero.L 31530 585 138)] (L 0 0 0).
Definition chosen l:=nth l [(ReadZero.L 31512 523 490);(ReadZero.L 31518 538 281);(ReadZero.L 31524 570 627);(ReadZero.L 31531 618 6)] (L 0 0 0).
Definition valid l:=nth l [(ReadZero.L 224486 464 607);(ReadZero.L 224520 464 608);(ReadZero.L 224555 464 609);(ReadZero.L 224591 464 610)] (L 0 0 0).
Definition inv l:=nth l [(ReadZero.L 31514 526 257);(ReadZero.L 31520 541 198);(ReadZero.L 31527 575 305)] (L 0 0 0).
Definition pin:=StqFastTypeQBDSelect.write.
Definition at_link a w:=located (ReadZero.page a) (idx a) (id a) w.
Definition drives a e:=row_at cells (ReadZero.page a) (idx a)=Some (assignment (id a) 16 e).
Definition op a:=node (id a).
Definition amp a b:=VExprBinOp VBinBAnd (op a) (op b).
Definition fill e:=Arb.double 8 (Arb.double 4 (Arb.double 2 (Arb.double 1 e))).
Lemma expand d st e b :
  ev d st e = value 1 (Z.b2z b) ->
  ev d st (fill e) = value 16 (if b then 2^16-1 else 0).
Proof.
  intro T. unfold fill,Arb.double. pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as P.
  pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) P P) as Q.
  pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) Q Q) as R.
  pose proof (Pack.evaluate_join d st 8 _ _ _ _ ltac:(lia) R R) as S.
  destruct b;exact S.
Qed.
Definition spread v:=fill (op v).
Definition port j:=at_link (free j) 16 /\ at_link (mask j) 16 /\ at_link (valid j) 1 /\
 drives (chosen j) (amp (free j) (mask j)) /\
 drives (pin j) (VExprBinOp VBinBAnd (op (chosen j)) (spread (valid j))).
Definition step j:=drives (inv j) (VExprUniOp VUniNeg (RV.resize 16 (op (pin j)))) /\
 drives (free (S j)) (amp (free j) (inv j)).
Lemma ports j : (j<4)%nat -> port j.
Proof. intro J. do 4 (destruct j;[vm_compute;repeat split|]);lia. Qed.
Lemma steps j : (j<3)%nat -> step j.
Proof. intro J. do 3 (destruct j;[vm_compute;repeat split|]);lia. Qed.
Section Selection.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Local Notation G:=(good d st 16).
Lemma get a : at_link a 16 -> G (op a) (val a).
Proof. intro L. exact (PhysicalPc.get _ _ H _ _ _ _ L). Qed.
Lemma and_gate a b c x y :
 drives c (amp a b) -> G (op a) x -> G (op b) y ->
 G (op c) (Z.land x y).
Proof. intros C A B. exact (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
 (clear_bits _ _ 16 ltac:(lia) _ _ _ _ A B)). Qed.
Definition bits a:=if flag st (id a) then 2^16-1 else 0.
Lemma sent j : (j<4)%nat ->
 G (op (pin j)) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j))).
Proof.
 intro J. destruct (ports j J) as (F & M & V & A & B).
 pose proof (and_gate _ _ _ _ _ A (get _ F) (get _ M)) as X.
 pose proof (expand d st (op (valid j)) _ (tap_bit _ _ H _ _ _ V)) as Y.
 assert (Q:G (spread (valid j)) (bits (valid j))).
 { 
   unfold bits. destruct (flag st (id (valid j)));split;try lia;exact Y. }
 exact (wiring _ _ H _ _ _ _ _ _ B ltac:(lia) (clear_bits _ _ 16 ltac:(lia) _ _ _ _ X Q)).
Qed.
Lemma next j : (j<3)%nat ->
 val (free (S j))=Z.land (val (free j)) (2^16-1-val (pin j)).
Proof.
 intro J. destruct (steps j J) as [A B]. pose proof (sent j ltac:(lia)) as V.
 pose proof (same _ _ _ _ _ V) as E. unfold val at 3. rewrite E.
 destruct V as [W X].
 assert (T:G (RV.resize 16 (op (pin j))) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j)))).
 { split;[exact W|]. exact (Pack.resize_same d st 16 _ _ ltac:(lia) W X). }
 pose proof (wiring _ _ H _ _ _ _ _ _ A ltac:(lia) (invert d st 16 _ _ T)) as R.
 exact (same _ _ _ _ _ (and_gate _ _ _ _ _ B (get _ (proj1 (ports j ltac:(lia)))) R)).
Qed.
Definition marked a i:=Z.testbit (val a) (Z.of_nat i).
Lemma before j i : (j<4)%nat -> marked (pin j) i=true -> marked (free j) i=true.
Proof.
 intro J. unfold marked,val. rewrite (same _ _ _ _ _ (sent j J)),!Z.land_spec.
 intros E. apply andb_true_iff in E as [E _]. exact (proj1 (proj1 (andb_true_iff _ _) E)).
Qed.
Lemma after j i : (j<3)%nat -> (i<16)%nat ->
 marked (free (S j)) i=marked (free j) i && negb (marked (pin j) i).
Proof.
 intros J I. unfold marked. rewrite next,Z.land_spec,MatchFtqEdge.invert_bit by lia. reflexivity.
Qed.
Lemma exclude p q i : (i<16)%nat -> (p<q<4)%nat ->
 marked (pin p) i=true -> marked (free q) i=false.
Proof.
 intros I B A. induction q as [|q IH];[lia|]. rewrite after by lia.
 destruct (Nat.eq_dec q p) as [->|N].
 - rewrite A,andb_false_r. reflexivity.
 - rewrite IH by lia. reflexivity.
Qed.

Lemma selected i p : (i<16)%nat -> (p<4)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) p -> marked (pin p) i=true.
Proof.
 intros I P S. exact (StqFastTypeQBDSelect.selected st (StqFastTypeQBDSelect.put i) _ p
   ltac:(apply Nat2Z.is_nonneg) (StqFastTypeQBDSelect.write_masks _ I) S).
Qed.
Theorem unique i p q : (i<16)%nat -> (p<4)%nat -> (q<4)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) p ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) q -> p=q.
Proof.
 intros I P Q A B. pose proof (selected _ _ I P A) as X. pose proof (selected _ _ I Q B) as Y.
 destruct (Nat.lt_trichotomy p q) as [T|[T|T]];[|exact T|].
 - pose proof (exclude p q i I ltac:(lia) X). pose proof (before q i Q Y). congruence.
 - pose proof (exclude q p i I ltac:(lia) Y). pose proof (before p i P X). congruence.
Qed.
End Selection.
End StqFastTypeQBDExclusive.
