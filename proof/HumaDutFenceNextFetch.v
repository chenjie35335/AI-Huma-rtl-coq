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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
From Huma Require Import HumaDutFenceNextSlot HumaDutIrqFront HumaDutIrqExact
 HumaDutLoadHistory HumaDutReadTree HumaDutLoadFetch HumaDutFetchLine HumaDutModeTrace.
From Huma Require HumaStoreChecker.
Module FenceFetch.
Import RobFlags LoadDecode.
Definition permitted priv status := negb ((priv <? 1) ||
  ((priv =? 1) && (bitSlice status 20 21 =? 1))).
Lemma tvm d st : observed d st ->
  flag st 74394 = permitted (word st 232776) (word st 232778).
Proof.
  intro H. destruct (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as [N X].
  change (0<=word st 232776<4) in N. unfold rd in X.
  assert (R : word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3) by lia.
  assert (S : PhysicalGuard.read d st 208616 (word st 232776 =? 1)).
  { apply (compute _ _ H 208616 1 11 67 (test (node 232776) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
    unfold test,ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (U : PhysicalGuard.read d st 223439 (word st 232776 <? 1)).
  { apply (compute _ _ H 223439 1 11 72 (VExprBinOp VBinLt (node 232776) (RV.lit 2 1))
      _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X.
    destruct R as [-> | [-> | [-> | ->]]];reflexivity. }
  pose proof (RobFlags.bit_at _ _ H (Tap 232778 32 (Some 20) 846 812)
    ltac:(vm_compute;repeat constructor;discriminate)) as T.
  pose proof (TrapLogic.band _ _ H 223428 42 280 (node 208616)
    (tap_expr 1 (Tap 232778 32 (Some 20) 846 812)) _ _ ltac:(vm_compute;reflexivity) S T) as B.
  pose proof (gate_or _ _ H 223448 94 947 223439 223428 _ _
    ltac:(vm_compute;reflexivity) U B) as C.
  pose proof (ReadTree.select_bit _ _ H 74394 104 716 223448 (RV.lit 1 0) (RV.lit 1 1)
    _ false true ltac:(vm_compute;reflexivity) C
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as D.
  rewrite (ReadRoute.bit_value _ _ _ _ D). unfold permitted.
  reflexivity.
Qed.

Definition sf_key x := Z.lor (Z.shiftl (bitSlice x 25 32) 25) (bitSlice x 0 15).
Lemma canonical st : FenceDecode.sf_code st mod 2^32 = sf_key (word st 209152).
Proof.
  unfold FenceDecode.sf_code,sf_key,parts. set (x := word st 209152).
  pose proof (bitSlice_bounds 25 32 x) as A. pose proof (bitSlice_bounds 0 15 x) as B.
  change (0<=bitSlice x 25 32<2^7) in A. change (0<=bitSlice x 0 15<2^15) in B.
  rewrite !Zmod_0_l,!Z.shiftl_0_l,!Z.lor_0_l by lia.
  rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ B),(Z.mod_small (bitSlice x 0 15) (2^25) ltac:(lia)).
  apply Z.mod_small. apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl).
  - lia.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - lia.
Qed.
Definition commit old i k := kind old i = k /\ CsrIrq.synchronous old = false.
Definition decoded old i x :=
  (LoadHistory.key x = 0x000f -> commit old i 8) /\
  (LoadHistory.key x = 0x100f -> commit old i 13) /\
  (sf_key x = 0x12000073 -> permitted (TrapLogic.mode old) (word old 235490) = true ->
    commit old i 12).
Definition alignment old st i :=
  CsrIrq.taken old = false -> accepted st = true ->
  decoded old i (FetchLine.instruction old i).
Theorem contract start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  alignment old st i -> FenceTrace.contract st i.
Proof.
  intros L old st i V A. destruct (CsrIrq.taken old) eqn:T.
  - exact (proj2 (proj2 (IrqFront.front _ _ _ _ L V (IrqExact.accepted _ _ _ _ i L V T)))).
  - apply (FenceSlot.contract _ _ _ _ L V). intros B _.
    destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    assert (P : forall k, commit old i k -> FenceSlot.commit old i k).
    { intros k [K R]. split;[exact K|].
      rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))),T,R. reflexivity. }
    destruct (Frame.at_edge _ _ _ _ L) as [e G].
    pose proof (LoadFetch.fetch _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) V)) as F.
    pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as Q.
    destruct (ModeTrace.captured _ _ _ _ L) as [M [_ U]]. fold st old i in F,Q,M,U.
    unfold hit,FenceDecode.sf_hit. rewrite LoadHistory.canonical,canonical. fold st in B |- *. rewrite F,B,Q,(tvm e st G),M,U.
    destruct (A T B) as [X [Y Z0]]. split;[|split].
    + intro J. apply P,X. symmetry. exact (proj1 (Z.eqb_eq _ _) J).
    + intro J. apply P,Y. symmetry. exact (proj1 (Z.eqb_eq _ _) J).
    + intros J R. apply P,Z0;[symmetry;exact (proj1 (Z.eqb_eq _ _) J)|exact R].
Qed.
End FenceFetch.
