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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
Module LdEnable.
(* INST_LOAD is type 5 of the retired instruction. The EXU's UOP_LOAD
   tag has a different encoding, and can also represent part of an AMO. *)
Definition kind st i := bitSlice (word st (Dest.row i)) 0 5.
Definition trap st := CsrIrq.taken st || CsrIrq.synchronous st.
Definition valid st i := (EdgeRetire.rob_valid st i =? 1) && (kind st i =? 5) && negb (trap st).
Definition type_tap i := Tap (Dest.row i) 147 (Some 0) 217 (42+i).
Definition live_tap i := Tap 58583 8 (Some (Z.of_nat i)) 296 549.
Definition compare i := nth i [177055;177067;177079;177090;177101;177112;177123;177135] 0.
Definition enable i := nth i ld_en_in (Tap 0 0 None 0 0).
Definition cert i :=
  let k := compare i in let e := enable i in
  proper 5 (type_tap i) /\ proper 1 (live_tap i) /\
  row_at cells (Dest.pg i) (5+Dest.ix i) =
    Some (assignment k 1 (VExprBinOp VBinEq (tap_expr 5 (type_tap i)) (RV.lit 5 5))) /\
  row_at cells 298 (1057+i) =
    Some (assignment (k+1) 1 (Dest.conjunction (tap_expr 1 (live_tap i)) k)) /\
  row_at cells (page e) (index e) =
    Some (assignment (key e) 1 (Dest.conjunction (node (k+1)) 177137)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma no_trap : B 177137 (negb (trap st)).
Proof.
  pose proof (proj2 (CsrIrq.actual d st H)) as E.
  apply (compute _ _ H 177137 1 295 77 (VExprUniOp VUniNot (node 89897)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in E.
  rewrite E. unfold trap. destruct (CsrIrq.taken st || CsrIrq.synchronous st); reflexivity.
Qed.
Lemma decoded i : cert i -> word st (key (enable i)) = Z.b2z (valid st i).
Proof.
  intros (T & L & K & A & E).
  destruct (good_tap _ _ H 5 _ ltac:(lia) T) as [X V].
  change (0 <= kind st i < 2^5) in X.
  change (ev d st (tap_expr 5 (type_tap i)) = value 5 (kind st i)) in V.
  assert (M : B (compare i) (kind st i =? 5)).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite V.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((kind st i mod 2^5) =? 5)))) =
            value 1 (Z.b2z (kind st i =? 5))).
    rewrite (Z.mod_small _ _ X). destruct (kind st i =? 5); reflexivity. }
  destruct (good_tap _ _ H 1 _ ltac:(lia) L) as [Y W].
  change (0 <= EdgeRetire.rob_valid st i < 2) in Y.
  change (ev d st (tap_expr 1 (live_tap i)) = value 1 (EdgeRetire.rob_valid st i)) in W.
  assert (R : EdgeRetire.rob_valid st i = Z.b2z (EdgeRetire.rob_valid st i =? 1)).
  { remember (EdgeRetire.rob_valid st i) as x.
    assert (x=0 \/ x=1) as [-> | ->] by lia; reflexivity. }
  rewrite R in W.
  pose proof (Dest.combine _ _ H _ _ _ _ _ _ _ A W M) as U.
  pose proof (Dest.combine _ _ H _ _ _ _ _ _ _ E U no_trap) as F.
  unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ F)). reflexivity.
Qed.
End Run.
End LdEnable.
