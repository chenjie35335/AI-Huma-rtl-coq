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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutMatchFtqLogic HumaDutFtqPcIndex.
Import Pack Select FtqPcIndex ArbBus.
Module PipelineFillMux.
Definition row26 i:=p (271379+i) 874 (127+i).
Definition array:=(Cat (Cat (Cat (Wire 26 (direct (row26 0) 26)) (Wire 26 (direct (row26 1) 26))) (Cat (Wire 26 (direct (row26 2) 26)) (Wire 26 (direct (row26 3) 26)))) (Cat (Cat (Wire 26 (direct (row26 4) 26)) (Wire 26 (direct (row26 5) 26))) (Cat (Wire 26 (direct (row26 6) 26)) (Wire 26 (direct (row26 7) 26))))).
Definition head st:=word st 185497.
Definition port k:=VExprBinOp VBinShr (ArbBus.expr array) (VExprBinOp VBinMul (low k 3) (RV.num 26)).
Definition inverse := VExprUniOp VUniNeg (RV.resize 4 (join 4 3 (RV.lit 1 0) (node 185497))).
Definition start q:=(7-q)*26.
Definition entry st q:=Z.shiftr (val st array mod 2^208) (start q) mod 2^26.
Lemma registers : ArbBus.valid array.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma total:width array=208. Proof. reflexivity. Qed.
Lemma cert:
 atwidth (p 185497 128 218) 3 /\
 row_at cells 130 308 = Some (assignment 185763 4 inverse) /\
 row_at cells 132 565 = Some (assignment 185764 1 (bound 185763 3)) /\
 row_at cells 132 563 = Some (assignment 185707 26 (port 185763)) /\
 row_at cells 133 1002 = Some (assignment 185708 26 (VExprCond (node 185764) (node 185707) (node 364659))) /\
 row_at cells 156 770 = Some (assignment 185709 26 (VExprCond (upper 185763 3) (node 185708) (node 364660))) /\
 input_at 364659 1 123 /\ input_at 364660 1 124.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma indexed q:0<=q<8 -> field array (start q) 26=Some (Some (direct (row26 q) 26)).
Proof.
 intros Q. assert (K:q=Z.of_nat (Z.to_nat q)) by lia.
 rewrite K. remember (Z.to_nat q) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma queue_shift k q :
  0 <= q < 8 -> E (low k 3) = value 3 (7-q) ->
  E (RV.resize 26 (port k)) = value 26 (entry st q).
Proof.
  intros Q L. pose proof (proj2 (ArbBus.evaluate _ _ _ H registers)) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^208)
      ((((7-q) mod 2^3)*26) mod 2^32) mod 2^26) 26 false)
    (Build_SZ (2^26-1) 26 false))) = value 26 (entry st q)).
  rewrite (Z.mod_small (7-q) (2^3) ltac:(lia)),(Z.mod_small ((7-q)*26) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma inv_value x : 0<=x<8 -> rd d st 185497 = value 3 x ->
  E (RV.resize 4 inverse) = value 4 (15-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 8 (destruct i;[reflexivity|]);lia.
Qed.
Theorem read : routed d st -> 0<=head st<8 /\ word st 185709 = entry st (head st).
Proof.
  intro U. destruct cert as (T&I&C&X&M&Y&A&F).
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [R V]. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv_value _ R V)) as D.
  destruct (FtqPcIndex.valid d st 185763 3 (head st) (or_introl eq_refl) R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (queue_shift _ _ R Q)) as Raw.
  assert (B:0<=entry st (head st)<2^26) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ A)) as Mid.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)) as Out.
  exact (MatchFtqBus.same d st 185709 26 _ (conj B Out)).
Qed.
End Run.
End PipelineFillMux.
