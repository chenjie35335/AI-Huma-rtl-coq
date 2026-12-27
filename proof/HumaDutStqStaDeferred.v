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
Module StqStaDeferred.
Local Opaque array.
Definition index st := word st 247232.
Definition lower := Pin 96100 104 1002.
Definition route := StqRead.Channel (Pin 247232 856 722) (Pin 96096 12 1326)
  (Pin 96097 55 1) (Pin 96098 56 0) (Pin 362334 0 172)
  (Pin 96099 95 403) (Pin 362335 0 173).
Definition complement := VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (node 247232))).
Lemma routes :
  at_pin (StqRead.rob route) 6 /\ drives (StqRead.inv route) 7 complement /\
  drives (StqRead.signed_ok route) 1 (StqRead.guard route) /\
  drives (StqRead.shifted route) 166 (port 96096) /\
  StqRead.routed_input (StqRead.missing route) /\ StqRead.routed_input (StqRead.unknown route) /\
  drives (StqRead.middle route) 166 (VExprCond (node 96097) (node 96098) (node 362334)) /\
  drives lower 166 (VExprCond (StqRead.high route) (node 96099) (node 362335)).
Proof. vm_compute. repeat constructor. Qed.
Lemma all_va : forallb (fun n => field_at (Z.of_nat n) 119 22 32) (seq 0 64) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields q : 0<=q<64 -> field_at q 119 22 32 = true.
Proof.
  intro B. pose proof (proj1 (forallb_forall _ _) all_va (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as X.
  cbv beta in X. now rewrite Z2Nat.id in X by lia.
Qed.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Lemma decode :
  let q:=index st in
  0<=q<64 /\ E (low 96096 6) = value 6 (63-q) /\
  E (StqRead.high route) = value 1 1 /\ R 96097 = value 1 1.
Proof.
  intro q. destruct routes as (P & A & B & _).
  destruct (full _ _ H (StqRead.rob route) 6 ltac:(lia) P) as [N S].
  change (0<=q<64) in N. change (ev d st (node 247232) = value 6 q) in S.
  split;[exact N|].
  assert (Q : exists i:nat, (i < 64)%nat /\ q = Z.of_nat i).
  { exists (Z.to_nat q). lia. }
  destruct Q as [i [I J]].
  assert (X : R 96096 = value 7 (127-q)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,complement,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    rewrite S,J. do 64 (destruct i;[reflexivity|]). lia. }
  unfold rd in X. split;[|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - unfold ev,StqRead.high,ref,node. cbn [evalExpr route StqRead.inv id]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - apply (compute _ _ H _ _ _ _ _ _ B).
    unfold ev,StqRead.guard,sign,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits route StqRead.inv id].
    rewrite X,J. do 64 (destruct i;[reflexivity|]). lia.
Qed.
Lemma read : routed d st ->
  0<=index st<64 /\ word st 96100 = item st (index st).
Proof.
  intro U. destruct routes as (_ & _ & _ & C & I & J & D & F).
  destruct decode as [Q [L [X Y]]]. split;[exact Q|].
  assert (W : 0 <= item st (index st) < 2^166) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ C (StqRead.array_shift _ _ H _ _ Q L)) as V.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W Y V (U _ _ _ I)) as R1.
  exact (result _ _ H _ _ _ _ F (mux_value _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) W X R1 (U _ _ _ J))).
Qed.
End Read.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st:=fst (snapshots j) in
  grab st lower 119 32 = StqStaHistory.addr env snapshots j (index st).
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  assert (R:routed d st).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
  destruct (read _ _ H R) as [Q V]. fold st in Q,V.
  unfold grab. cbn [id lower]. rewrite V.
  exact (eq_trans (field_value st _ 119 22 32 32 Q (fields _ Q) ltac:(lia) ltac:(lia))
    (StqStaVirtualTrace.actual _ _ _ _ _ L Q)).
Qed.
End StqStaDeferred.
