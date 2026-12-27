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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
Module PtwAccess.
Module PA := HumaPtwAccess.
Definition effective st (ins:bool) :=
  if ins then word st 235493
  else if Z.testbit (word st 235490) 17 then bitSlice (word st 235490) 11 13 else word st 235493.
Definition sum st := Z.testbit (word st 235490) 18.
Definition mxr st := Z.testbit (word st 235490) 19.
Definition allowed st b op mode :=
  PA.permitted (saved st b Perm) op mode (sum st) (mxr st).
Definition denied st b op mode := (saved st b Fault =? 1) || negb (allowed st b op mode).
Definition expected st b op mode :=
  let z:=PtwAligned.packet st b in let x:=PtwResult.final_pte z in
  match HumaPtw.sv32_kind x (PtwResult.upper z) with
  | HumaPtw.Leaf => negb (PA.permitted x op mode (sum st) (mxr st))
  | _ => true
  end.
Theorem permission start env snaps j b op mode :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st (PtwKeep.cust b)=true ->
  PA.access_event (saved st b Perm) op mode (sum st) (mxr st) (allowed st b op mode) /\
  denied st b op mode=expected st b op mode.
Proof.
  intros L st R. destruct (PtwResult.response_spec _ _ _ _ _ L R) as
    [(K & F & _ & P & _) | (K & F & _ & P & _)];fold st in K,F,P;
    unfold denied,allowed,expected;rewrite K,F,P;split.
  - apply PA.sv32_permission_refinement. lia.
  - reflexivity.
  - apply PA.sv32_permission_refinement. exact (bitSlice_bounds 0 8 _).
  - rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
    unfold PA.permitted. change (8-0) with 8. destruct op,mode;repeat rewrite Z.mod_pow2_bits_low by lia;reflexivity.
Qed.

Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma one k w p n i : located p n k w -> 0<=i<w -> w<2^32 ->
  ev d st (tap_expr 1 (Tap k w (Some i) p n)) = value 1 (Z.b2z (Z.testbit (word st k) i)).
Proof.
  intros X I W. rewrite (RobFlags.bit_at d st H).
  - cbn [pick Bus.key Bus.offset]. rewrite Reclaim.extract by lia. reflexivity.
  - split; [exact X|cbn;lia].
Qed.
Lemma zero k p n a m j :
  row_at cells p n = Some (assignment k 1 (VExprUniOp VUniNot (node a))) ->
  located m j a 2 -> B k (word st a =? 0).
Proof.
  intros R F. destruct (PhysicalPc.get _ _ H _ _ _ _ F) as [W X].
  apply (compute _ _ H _ _ _ _ _ _ R).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in X. rewrite X.
  change (0<=word st a<4) in W. generalize W. generalize (word st a).
  intros z J. assert (z=0 \/ z=1 \/ z=2 \/ z=3) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
Lemma privilege :
  word st 93916=effective st false.
Proof.
  pose proof (one 235490 32 848 849 17 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as A.
  destruct (good_tap d st H 2 (Tap 235490 32 (Some 11) 848 849)
    ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [W X].
  destruct (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) as [T Y].
  apply (MatchFtqBus.same d st 93916 2).
  change (0<=bitSlice (word st 235490) 11 13<2^2) in W.
  assert (K:0<=effective st false<2^2) by (unfold effective;destruct (Z.testbit _ _);assumption).
  split;[exact K|].
  apply (compute d st H 93916 2 8 903 (VExprCond (tap_expr 1 (Tap 235490 32 (Some 17) 848 849))
    (tap_expr 2 (Tap 235490 32 (Some 11) 848 849)) (node 235493)) _ ltac:(vm_compute;reflexivity)).
  apply Pack.resize_same; [lia|exact K|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite A,X. unfold ev,node. cbn [evalExpr]. unfold rd in Y. rewrite Y.
  unfold effective. destruct (Z.testbit _ _);reflexivity.
Qed.
End Logic.
End PtwAccess.
