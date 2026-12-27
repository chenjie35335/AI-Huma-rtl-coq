From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStq HumaDutStqArray.
Import Stq StqArray.
From Huma Require Import HumaDutStqRead.
From Huma Require Import HumaDutStqTrace HumaDutStqWrite.
Import StqWrite StqTrace.

From Huma Require Import HumaDutMemReadyQueue.

Module NpcDeepStaTlbArray.

Local Opaque array.

Section General.
Variable r:StqRead.channel.
Variables address payload:pin.
Definition comp:= VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (ref address))).
Definition cert :=

 at_pin address 6 /\ drives (StqRead.inv r) 7 (comp) /\
 drives (StqRead.signed_ok r) 1 (StqRead.guard r) /\
 drives (StqRead.shifted r) 166 (port (id (StqRead.inv r))) /\
 StqRead.routed_input (StqRead.missing r) /\ StqRead.routed_input (StqRead.unknown r) /\
 drives (StqRead.middle r) 166 (VExprCond (ref (StqRead.signed_ok r)) (ref (StqRead.shifted r)) (ref (StqRead.missing r))) /\
 drives (payload) 166 (VExprCond (StqRead.high r) (ref (StqRead.middle r)) (ref (StqRead.unknown r))).

Hypothesis ports:cert.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E:=(ev d st).
Local Notation R:=(rd d st).
Lemma decode :
  let q:=word st (id address) in
  0<=q<64 /\ E (low (id (StqRead.inv r)) 6) = value 6 (63-q) /\
  E (StqRead.high r) = value 1 1 /\ R (id (StqRead.signed_ok r)) = value 1 1.
Proof.
  intro q. destruct (ports) as (P & A & B & _).
  destruct (full _ _ H address 6 ltac:(lia) P) as [N S].
  change (0<=q<64) in N. change (ev d st (node (id address)) = value 6 q) in S.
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
  0<=word st (id address)<64 /\ word st (id payload) = item st (word st (id address)).
Proof.
  intro U. destruct (ports) as (_ & _ & _ & C & I & J & D & F).
  destruct decode as [Q [L [X Y]]]. split;[exact Q|].
  assert (W : 0 <= item st (word st (id address)) < 2^166) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ C (StqRead.array_shift _ _ H _ _ Q L)) as V.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W Y V (U _ _ _ I)) as R1.
  exact (result _ _ H _ _ _ _ F (mux_value _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) W X R1 (U _ _ _ J))).
Qed.
End Read.

Theorem tag start env s j : DutTrace.legal start env s j ->
 let st:=fst (s j) in grab st payload 38 7=StqTrace.ff st (word st (id address)) 15 7.
Proof.
 intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (read _ _ H U) as [Q V]. fold st in Q,V.
 pose proof (MemReadyQueue.fields _ Q) as K. unfold MemReadyQueue.layout in K. rewrite !andb_true_iff in K.
 unfold grab. rewrite V. exact (field_value st _ 38 15 7 7 Q (proj2 (proj1 K)) ltac:(lia) ltac:(lia)).
Qed.
End General.
End NpcDeepStaTlbArray.
