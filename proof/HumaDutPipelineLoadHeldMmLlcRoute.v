From Huma Require Import HumaDutStore.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcEntryPins HumaDutPipelineLoadHeldMmLlcBits.
Module PipelineLoadHeldMmLlcRoute.
Import PipelineLoadHeldMmLlcEntryPins PipelineLoadHeldMmLlcBits.
Definition sel (i:nat):=nth i [
 (L 196795 160 744);
 (L 196802 160 745);
 (L 196808 160 746);
 (L 196815 160 747);
 (L 196822 160 748);
 (L 196828 160 749);
 (L 196834 160 750);
 (L 196843 160 751)] (L 0 0 0).
Definition mid (i:nat):=nth i [
 (L 196794 159 321);
 (L 196801 159 322);
 (L 196807 159 323);
 (L 196814 159 324);
 (L 196821 159 325);
 (L 196827 159 326);
 (L 196833 159 327);
 (L 196842 159 328)] (L 0 0 0).
Definition comp (i:nat):=nth i [
 (L 196793 156 848);
 (L 196800 156 849);
 (L 196806 156 850);
 (L 196813 156 851);
 (L 196819 156 852);
 (L 196826 156 853);
 (L 196832 156 854);
 (L 196841 156 855)] (L 0 0 0).
Definition master (i:nat):=nth i [
 (L 197509 161 941);
 (L 197527 163 168);
 (L 197554 168 186);
 (L 197581 190 484);
 (L 197610 192 92);
 (L 197637 194 6);
 (L 197665 196 330);
 (L 197693 197 210)] (L 0 0 0).
Definition mastermask (i:nat):=nth i [
 (L 197509 161 941);
 (L 197526 161 945);
 (L 197553 161 949);
 (L 197580 161 953);
 (L 197609 161 957);
 (L 197636 161 961);
 (L 197664 161 965);
 (L 197692 161 969)] (L 0 0 0).
Definition tid (i:nat):=nth i [
 (L 197510 161 942);
 (L 197529 163 169);
 (L 197556 168 187);
 (L 197583 190 485);
 (L 197612 192 93);
 (L 197639 194 7);
 (L 197667 196 331);
 (L 197696 197 211)] (L 0 0 0).
Definition tidmask (i:nat):=nth i [
 (L 197510 161 942);
 (L 197528 161 946);
 (L 197555 161 950);
 (L 197582 161 954);
 (L 197611 161 958);
 (L 197638 161 962);
 (L 197666 161 966);
 (L 197695 161 970)] (L 0 0 0).

Definition choices i:=
 drives (comp i) 1 (if Nat.eqb i 0 then not5 (node 194762) else VExprBinOp VBinEq (node 194762) (RV.lit 3 (Z.of_nat i))) /\
 drives (mid i) 1 (la (node 196840) (op (comp i))) /\
 drives (sel i) 1 (la (op (mid i)) (op (cell i 268702))) /\
 atwidth (cell i 268702) 1 /\ atwidth (cell i 268696) 2 /\ atwidth (cell i 268693) 4 /\
 drives (mastermask i) 2 (VExprBinOp VBinBAnd (op (cell i 268696)) (spread 2 (op (sel i)))) /\
 drives (tidmask i) 4 (VExprBinOp VBinBAnd (op (cell i 268693)) (spread 4 (op (sel i)))).
Definition chains i:=
 drives (master (S i)) 2 (VExprBinOp VBinBOr (op (master i)) (op (mastermask (S i)))) /\
 drives (tid (S i)) 4 (VExprBinOp VBinBOr (op (tid i)) (op (tidmask (S i)))) /\
 atwidth (master i) 2 /\ atwidth (mastermask (S i)) 2 /\ atwidth (tid i) 4 /\ atwidth (tidmask (S i)) 4.
Lemma choices_ok i : (i<8)%nat -> choices i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma chains_ok i : (i<7)%nat -> chains i.
Proof. intro I. do 7 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition selected st i := flag st 196840 && (word st 194762 =? Z.of_nat i) && flag st (line i 268702).
Lemma masked_pair d st i (H:observed d st) (I:(i<8)%nat) :
 word st (id (mastermask i))=(if selected st i then word st (line i 268696) else 0) /\
 word st (id (tidmask i))=(if selected st i then word st (line i 268693) else 0).
Proof.
 destruct (choices_ok i I) as (D&E&F&V&M&T&A&B).
 assert (C:ev d st (op (comp i))=NativeStore.value 1 (Z.b2z (word st 194762 =? Z.of_nat i))).
 { destruct i.
   - destruct (PhysicalPc.get _ _ H 194762 3 134 11 ltac:(vm_compute;auto)) as [W R].
     apply (compute _ _ H 196793 1 156 848 (VExprUniOp VUniNot (node 194762)) _ D).
     unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in R. rewrite R.
     change (0<=word st 194762<8) in W. generalize W. generalize (word st 194762).
     intros z J. assert (z=0 \/ z=1 \/ z=2 \/ z=3 \/ z=4 \/ z=5 \/ z=6 \/ z=7) by lia.
     destruct H0 as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity.
   - apply (NpcDeepIqBranch.equal d st H (comp (S i)) 3 (node 194762) (RV.lit 3 (Z.of_nat (S i))) _ _ D
       (PhysicalPc.get _ _ H 194762 3 134 11 ltac:(vm_compute;auto))).
     split;[change (0<= Z.of_nat (S i)<8);lia|reflexivity]. }
 pose proof (PtwNext.land d st H _ _ _ _ _ _ _ E (tap_bit d st H 196840 111 519 ltac:(vm_compute;auto)) C) as J.
 pose proof (PtwNext.land d st H _ _ _ _ _ _ _ F J (tap_bit d st H _ _ _ V)) as G.
 split.
 - exact (mask_gate d st H 2 _ _ _ _ (or_introl eq_refl) A M G).
 - exact (mask_gate d st H 4 _ _ _ _ (or_intror eq_refl) B T G).
Qed.
End PipelineLoadHeldMmLlcRoute.
