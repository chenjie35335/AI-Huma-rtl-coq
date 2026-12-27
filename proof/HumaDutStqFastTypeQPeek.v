From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqStaHistory HumaDutStqStaVirtualTrace.
From Huma Require Import HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutMemReadyQueue.
Module StqFastTypeQPeek.
Import StqFastTypeQPulse StqFastTypeQValid.
Local Opaque array.
Definition route i:=nth i [StqRead.Channel (Pin 95462 403 361) (Pin 95796 406 651) (Pin 95797 412 6) (Pin 95798 413 0) (Pin 362320 0 158) (Pin 95799 415 853) (Pin 362321 0 159);
 StqRead.Channel (Pin 95463 436 934) (Pin 95802 440 573) (Pin 95803 443 561) (Pin 95804 444 0) (Pin 362322 0 160) (Pin 95805 447 402) (Pin 362323 0 161);
 StqRead.Channel (Pin 95464 463 219) (Pin 95807 465 215) (Pin 95808 467 501) (Pin 95809 468 0) (Pin 362324 0 162) (Pin 95810 471 52) (Pin 362325 0 163)] (StqRead.Channel (Pin 95462 403 361) (Pin 95796 406 651) (Pin 95797 412 6) (Pin 95798 413 0) (Pin 362320 0 158) (Pin 95799 415 853) (Pin 362321 0 159)).
Definition comp i:= VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (ref (slot i)))).
Definition cert i :=
 let r:=route i in
 at_pin (slot i) 6 /\ drives (StqRead.inv r) 7 (comp i) /\
 drives (StqRead.signed_ok r) 1 (StqRead.guard r) /\
 drives (StqRead.shifted r) 166 (port (id (StqRead.inv r))) /\
 StqRead.routed_input (StqRead.missing r) /\ StqRead.routed_input (StqRead.unknown r) /\
 drives (StqRead.middle r) 166 (VExprCond (ref (StqRead.signed_ok r)) (ref (StqRead.shifted r)) (ref (StqRead.missing r))) /\
 drives (StqFastTypeQPulse.field i) 166 (VExprCond (StqRead.high r) (ref (StqRead.middle r)) (ref (StqRead.unknown r))).
Lemma routes b : (b<3)%nat -> cert b.
Proof. intro I. do 3 (destruct b;[vm_compute;repeat constructor|]);lia. Qed.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Variable b:nat.
Hypothesis J0:(b<3)%nat.
Local Notation r:=(route b).
Local Notation E:=(ev d st).
Local Notation R:=(rd d st).
Lemma decode :
  let q:=target st b in
  0<=q<64 /\ E (low (id (StqRead.inv r)) 6) = value 6 (63-q) /\
  E (StqRead.high r) = value 1 1 /\ R (id (StqRead.signed_ok r)) = value 1 1.
Proof.
  intro q. destruct (routes _ J0) as (P & A & B & _).
  destruct (full _ _ H (slot b) 6 ltac:(lia) P) as [N S].
  change (0<=q<64) in N. change (ev d st (node (id (slot b))) = value 6 q) in S.
  split;[exact N|].
  assert (Q : exists i:nat, (i < 64)%nat /\ q = Z.of_nat i).
  { exists (Z.to_nat q). lia. }
  destruct Q as [i [I J]].
  assert (X : R (id (StqRead.inv r)) = value 7 (127-q)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,comp,ref,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    rewrite S,J. do 64 (destruct i;[reflexivity|]). lia. }
  unfold rd in X. split;[|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - unfold ev,StqRead.high,ref,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - apply (compute _ _ H _ _ _ _ _ _ B).
    unfold ev,StqRead.guard,sign,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite X,J. do 64 (destruct i;[reflexivity|]). lia.
Qed.
Lemma read : Bus.routed d st ->
  0<=target st b<64 /\ word st (id (StqFastTypeQPulse.field b)) = item st (target st b).
Proof.
  intro U. destruct (routes _ J0) as (_ & _ & _ & C & I & J & D & F).
  destruct decode as [Q [L [X Y]]]. split;[exact Q|].
  assert (W : 0 <= item st (target st b) < 2^166) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ C (StqRead.array_shift _ _ H _ _ Q L)) as V.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W Y V (U _ _ _ I)) as R1.
  exact (result _ _ H _ _ _ _ F (mux_value _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) W X R1 (U _ _ _ J))).
Qed.
End Read.
Theorem tag start env s j i : DutTrace.legal start env s j -> (i<3)%nat ->
 let st:=fst (s j) in owner st i=StqTrace.ff st (target st i) 15 7.
Proof.
 intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (read _ _ H i I U) as [Q V]. fold st in Q,V.
 pose proof (MemReadyQueue.fields _ Q) as K. unfold MemReadyQueue.layout in K. rewrite !andb_true_iff in K.
 unfold owner,grab. rewrite V. exact (field_value st _ 38 15 7 7 Q (proj2 (proj1 K)) ltac:(lia) ltac:(lia)).
Qed.
End StqFastTypeQPeek.
