From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
Import StqPack WalkIq.
Module WalkIqRead.
Definition inverse := VExprUniOp VUniNeg (RV.resize 5 (join 5 4 (RV.lit 1 0) (node 260608))).
Definition head st := word st 260608.
Definition result_word st := word st 177195.
Lemma wires :
  row_at cells 14 335 = Some (assignment 177191 5 inverse) /\
  row_at cells 58 148 = Some (assignment 177192 1 (bound 177191 4)) /\
  row_at cells 58 149 = Some (assignment 177193 447 (WalkIq.port 177191)) /\
  row_at cells 96 215 = Some (assignment 177194 447 (VExprCond (node 177192) (node 177193) (node 364170))) /\
  row_at cells 105 691 = Some (assignment 177195 447 (VExprCond (upper 177191 4) (node 177194) (node 364171))) /\
  input_at 364170 0 1848 /\ input_at 364171 0 1849.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<16 -> rd d st 260608 = value 4 x ->
  E (RV.resize 5 inverse) = value 5 (31-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma array_shift k q :
  0 <= q < 16 -> E (low k 4) = value 4 (15-q) ->
  E (RV.resize 447 (port k)) = value 447 (item st q).
Proof.
  intros Q L. pose proof (MatchFtq.evaluate _ _ _ H registers) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (pack st array mod 2^7152)
      ((((15-q) mod 2^4)*447) mod 2^32) mod 2^447) 447 false)
    (Build_SZ (2^447-1) 447 false))) = value 447 (item st q)).
  rewrite (Z.mod_small (15-q) (2^4) ltac:(lia)),(Z.mod_small ((15-q)*447) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read : routed d st -> 0<=head st<16 /\ result_word st = item st (head st).
Proof.
  intro U. destruct wires as (I & C & X & M & Y & T & F).
  destruct (PhysicalPc.get d st H 260608 4 866 45 ltac:(vm_compute;auto)) as [R W].
  change (0<=head st<16) in R. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ R W)) as D.
  destruct (WalkIqMask.valid4 _ _ _ _ R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ R Q)) as Raw.
  assert (B:0<=item st (head st)<2^447) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ T)) as Mid.
  exact (same d st 177195 447 _ (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)))).
Qed.
End Run.
End WalkIqRead.
