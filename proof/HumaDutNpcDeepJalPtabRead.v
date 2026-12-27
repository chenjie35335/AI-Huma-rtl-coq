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
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
Module NpcDeepJalPtabRead.
Definition head st:=word st 268363.
Definition inverse:=VExprUniOp VUniNeg (RV.resize 5 (join 5 4 (RV.lit 1 0) (node 268363))).
Definition array := (Cat (Cat (Cat (Cat (Wire 846 (Tap 268347 846 None 871 1084)) (Wire 846 (Tap 268354 846 None 871 1091))) (Cat (Wire 846 (Tap 268355 846 None 871 1092)) (Wire 846 (Tap 268356 846 None 871 1093)))) (Cat (Cat (Wire 846 (Tap 268357 846 None 871 1094)) (Wire 846 (Tap 268358 846 None 871 1095))) (Cat (Wire 846 (Tap 268359 846 None 871 1096)) (Wire 846 (Tap 268360 846 None 871 1097))))) (Cat (Cat (Cat (Wire 846 (Tap 268361 846 None 871 1098)) (Wire 846 (Tap 268362 846 None 871 1099))) (Cat (Wire 846 (Tap 268348 846 None 871 1085)) (Wire 846 (Tap 268349 846 None 871 1086)))) (Cat (Cat (Wire 846 (Tap 268350 846 None 871 1087)) (Wire 846 (Tap 268351 846 None 871 1088))) (Cat (Wire 846 (Tap 268352 846 None 871 1089)) (Wire 846 (Tap 268353 846 None 871 1090)))))).
Lemma registers : valid array.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma total : width array = 13536. Proof. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 4) (RV.num 846)).
Definition start q := (15-q)*846.
Definition item st q := Z.shiftr (val st array mod 2^13536) (start q) mod 2^846.
Definition result_word st := word st 172938.
Lemma wires :
  row_at cells 15 104 = Some (assignment 172933 5 inverse) /\
  row_at cells 64 51 = Some (assignment 172935 1 (bound 172933 4)) /\
  row_at cells 64 52 = Some (assignment 172936 846 (port 172933)) /\
  row_at cells 102 63 = Some (assignment 172937 846 (VExprCond (node 172935) (node 172936) (node 364006))) /\
  row_at cells 106 166 = Some (assignment 172938 846 (VExprCond (upper 172933 4) (node 172937) (node 364007))) /\
  input_at 364006 0 1702 /\ input_at 364007 0 1703.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<16 -> rd d st 268363 = value 4 x ->
  E (RV.resize 5 inverse) = value 5 (31-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma array_shift k q :
  0 <= q < 16 -> E (low k 4) = value 4 (15-q) ->
  E (RV.resize 846 (port k)) = value 846 (item st q).
Proof.
  intros Q L. pose proof (proj2 (ArbBus.evaluate _ _ _ H registers)) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^13536)
      ((((15-q) mod 2^4)*846) mod 2^32) mod 2^846) 846 false)
    (Build_SZ (2^846-1) 846 false))) = value 846 (item st q)).
  rewrite (Z.mod_small (15-q) (2^4) ltac:(lia)),(Z.mod_small ((15-q)*846) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read : routed d st -> 0<=head st<16 /\ result_word st = item st (head st).
Proof.
  intro U. destruct wires as (I & C & X & M & Y & T & F).
  destruct (PhysicalPc.get d st H 268363 4 871 1100 ltac:(vm_compute;auto)) as [R W].
  change (0<=head st<16) in R. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ R W)) as D.
  destruct (WalkIqMask.valid4 _ _ _ _ R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ R Q)) as Raw.
  assert (B:0<=item st (head st)<2^846) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ T)) as Mid.
  exact (same d st 172938 846 _ (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)))).
Qed.
End Run.
End NpcDeepJalPtabRead.
