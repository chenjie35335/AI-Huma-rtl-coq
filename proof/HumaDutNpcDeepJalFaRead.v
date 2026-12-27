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
Module NpcDeepJalFaRead.
Definition head st:=word st 260589.
Definition inverse:=VExprUniOp VUniNeg (RV.resize 5 (join 5 4 (RV.lit 1 0) (node 260589))).
Definition array := (Cat (Cat (Cat (Cat (Wire 32 (Tap 260573 32 None 866 10)) (Wire 32 (Tap 260580 32 None 866 17))) (Cat (Wire 32 (Tap 260581 32 None 866 18)) (Wire 32 (Tap 260582 32 None 866 19)))) (Cat (Cat (Wire 32 (Tap 260583 32 None 866 20)) (Wire 32 (Tap 260584 32 None 866 21))) (Cat (Wire 32 (Tap 260585 32 None 866 22)) (Wire 32 (Tap 260586 32 None 866 23))))) (Cat (Cat (Cat (Wire 32 (Tap 260587 32 None 866 24)) (Wire 32 (Tap 260588 32 None 866 25))) (Cat (Wire 32 (Tap 260574 32 None 866 11)) (Wire 32 (Tap 260575 32 None 866 12)))) (Cat (Cat (Wire 32 (Tap 260576 32 None 866 13)) (Wire 32 (Tap 260577 32 None 866 14))) (Cat (Wire 32 (Tap 260578 32 None 866 15)) (Wire 32 (Tap 260579 32 None 866 16)))))).
Lemma registers : valid array.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma total : width array = 512. Proof. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 4) (RV.num 32)).
Definition start q := (15-q)*32.
Definition item st q := Z.shiftr (val st array mod 2^512) (start q) mod 2^32.
Definition result_word st := word st 160228.
Lemma wires :
  row_at cells 14 331 = Some (assignment 160224 5 inverse) /\
  row_at cells 58 139 = Some (assignment 160225 1 (bound 160224 4)) /\
  row_at cells 58 140 = Some (assignment 160226 32 (port 160224)) /\
  row_at cells 96 211 = Some (assignment 160227 32 (VExprCond (node 160225) (node 160226) (node 363186))) /\
  row_at cells 105 686 = Some (assignment 160228 32 (VExprCond (upper 160224 4) (node 160227) (node 363187))) /\
  input_at 363186 0 882 /\ input_at 363187 0 883.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma inv x : 0<=x<16 -> rd d st 260589 = value 4 x ->
  E (RV.resize 5 inverse) = value 5 (31-x).
Proof.
  intros X A. unfold ev,inverse,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
  assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
  rewrite K. remember (Z.to_nat x) as i. do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma array_shift k q :
  0 <= q < 16 -> E (low k 4) = value 4 (15-q) ->
  E (RV.resize 32 (port k)) = value 32 (item st q).
Proof.
  intros Q L. pose proof (proj2 (ArbBus.evaluate _ _ _ H registers)) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^512)
      ((((15-q) mod 2^4)*32) mod 2^32) mod 2^32) 32 false)
    (Build_SZ (2^32-1) 32 false))) = value 32 (item st q)).
  rewrite (Z.mod_small (15-q) (2^4) ltac:(lia)),(Z.mod_small ((15-q)*32) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read : routed d st -> 0<=head st<16 /\ result_word st = item st (head st).
Proof.
  intro U. destruct wires as (I & C & X & M & Y & T & F).
  destruct (PhysicalPc.get d st H 260589 4 866 26 ltac:(vm_compute;auto)) as [R W].
  change (0<=head st<16) in R. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv _ R W)) as D.
  destruct (WalkIqMask.valid4 _ _ _ _ R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ R Q)) as Raw.
  assert (B:0<=item st (head st)<2^32) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ T)) as Mid.
  exact (same d st 160228 32 _ (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)))).
Qed.
End Run.
End NpcDeepJalFaRead.
