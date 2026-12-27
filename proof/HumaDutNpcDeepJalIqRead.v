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
Module NpcDeepJalIqRead.
Import WalkIqRead.
Definition array := (Cat (Cat (Cat (Cat (Wire 617 (Tap 260592 617 None 866 29)) (Wire 617 (Tap 260599 617 None 866 36))) (Cat (Wire 617 (Tap 260600 617 None 866 37)) (Wire 617 (Tap 260601 617 None 866 38)))) (Cat (Cat (Wire 617 (Tap 260602 617 None 866 39)) (Wire 617 (Tap 260603 617 None 866 40))) (Cat (Wire 617 (Tap 260604 617 None 866 41)) (Wire 617 (Tap 260605 617 None 866 42))))) (Cat (Cat (Cat (Wire 617 (Tap 260606 617 None 866 43)) (Wire 617 (Tap 260607 617 None 866 44))) (Cat (Wire 617 (Tap 260593 617 None 866 30)) (Wire 617 (Tap 260594 617 None 866 31)))) (Cat (Cat (Wire 617 (Tap 260595 617 None 866 32)) (Wire 617 (Tap 260596 617 None 866 33))) (Cat (Wire 617 (Tap 260597 617 None 866 34)) (Wire 617 (Tap 260598 617 None 866 35)))))).
Lemma registers : valid array.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma total : width array = 9872. Proof. reflexivity. Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 4) (RV.num 617)).
Definition start q := (15-q)*617.
Definition item st q := Z.shiftr (val st array mod 2^9872) (start q) mod 2^617.
Definition result_word st := word st 160399.
Lemma wires :
  row_at cells 14 335 = Some (assignment 177191 5 inverse) /\
  row_at cells 58 148 = Some (assignment 177192 1 (bound 177191 4)) /\
  row_at cells 58 147 = Some (assignment 160397 617 (port 177191)) /\
  row_at cells 96 214 = Some (assignment 160398 617 (VExprCond (node 177192) (node 160397) (node 363188))) /\
  row_at cells 105 690 = Some (assignment 160399 617 (VExprCond (upper 177191 4) (node 160398) (node 363189))) /\
  input_at 363188 0 884 /\ input_at 363189 0 885.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque array.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma array_shift k q :
  0 <= q < 16 -> E (low k 4) = value 4 (15-q) ->
  E (RV.resize 617 (port k)) = value 617 (item st q).
Proof.
  intros Q L. pose proof (proj2 (ArbBus.evaluate _ _ _ H registers)) as A. rewrite total in A.
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (val st array mod 2^9872)
      ((((15-q) mod 2^4)*617) mod 2^32) mod 2^617) 617 false)
    (Build_SZ (2^617-1) 617 false))) = value 617 (item st q)).
  rewrite (Z.mod_small (15-q) (2^4) ltac:(lia)),(Z.mod_small ((15-q)*617) (2^32) ltac:(lia)).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma read : routed d st -> 0<=head st<16 /\ result_word st = item st (head st).
Proof.
  intro U. destruct wires as (I & C & X & M & Y & T & F).
  destruct (PhysicalPc.get d st H 260608 4 866 45 ltac:(vm_compute;auto)) as [R W].
  change (0<=head st<16) in R. split;[exact R|].
  pose proof (compute _ _ H _ _ _ _ _ _ I (inv d st _ R W)) as D.
  destruct (WalkIqMask.valid4 _ _ _ _ R D) as [Q [G L]].
  pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
  pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ R Q)) as Raw.
  assert (B:0<=item st (head st)<2^617) by (apply Z.mod_pos_bound;lia).
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) B K Raw (U _ _ _ T)) as Mid.
  exact (same d st 160399 617 _ (conj B (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) B G Mid (U _ _ _ F)))).
Qed.
End Run.
End NpcDeepJalIqRead.
