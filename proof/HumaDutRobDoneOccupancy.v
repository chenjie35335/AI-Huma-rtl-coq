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
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneDrain HumaDutRobDoneHead HumaDutRobDoneCursor
 HumaDutRobDone HumaDutRobDoneStep HumaDutWbBase HumaDutInput HumaDutRetire.
Module RobOccupancy.
Definition used st := Z.of_nat (RobSpan.count st).
Definition incoming st := word st 58682.
Definition keep st := if flag st 57664 then word st 58833 else (Done.count st - used st) mod 256.
Definition update st := if flag st 89879 then 0 else (keep st + incoming st) mod 256.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation E := (ev d st).
Lemma recover : G 8 (node 89938) (keep st).
Proof.
  exact (mux _ _ H 89938 343 152 8 57664 (node 58833) (node 295630) _ _ _
    ltac:(vm_compute;reflexivity)
    ltac:(lia) (tap_bit _ _ H 57664 295 74 ltac:(vm_compute;auto))
    (good_tap d st H 8 (Tap 58833 8 None 42 138) ltac:(lia) ltac:(vm_compute;auto))
    (RobDrain.chain _ _ H)).
Qed.
Lemma incoming_ok : 0<=incoming st<16 /\
  E (join 8 4 (RV.lit 4 0) (node 58682)) = value 8 (incoming st).
Proof.
  destruct (good_tap d st H 4 (Tap 58682 4 None 473 322) ltac:(lia)
    ltac:(vm_compute;auto)) as [B V]. split; [exact B|].
  pose proof (join_value d st 4 4 (RV.lit 4 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl V) as R.
  rewrite (joined 4 4 0 _ ltac:(lia) ltac:(lia) ltac:(lia) B), Z.mul_0_l, Z.add_0_l in R.
  exact R.
Qed.
Lemma added : G 8 (node 89939) ((keep st + incoming st) mod 256).
Proof.
  destruct recover as [X A]. destruct incoming_ok as [Y V].
  split;[apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H 89939 8 475 290 (VExprBinOp VBinAdd (node 89938)
    (join 8 4 (RV.lit 4 0) (node 58682))) _ ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
  change (value 8 (Z.land (((keep st mod 2^8 + incoming st mod 2^8) mod 2^8) mod 2^8)
    (Z.ones 8)) = value 8 ((keep st+incoming st) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small (incoming st) (2^8)) by lia.
  reflexivity.
Qed.
Lemma selected (b:bool) : PhysicalGuard.read d st 2 b ->
  word st 295610 = if b then update st else 0.
Proof.
  intro R.
  assert (U:G 8 (node 295626) (update st)).
  { exact (mux d st H 295626 478 204 8 89879 (RV.lit 8 0) (node 89939) _ 0 _
      ltac:(vm_compute;reflexivity) ltac:(lia)
      (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
      ltac:(split;[lia|reflexivity]) added). }
  pose proof (RobHead.g d st H 295610 481 929 8 (node 295626) 0 b _
    ltac:(vm_compute;reflexivity) ltac:(lia) R ltac:(lia) (proj1 U) (proj2 U)) as M.
  unfold word. rewrite (WbBase.observed_pin d st _ _ _ M). reflexivity.
Qed.
Lemma ordinary : flag st 236994 = false -> flag st 57664 = false.
Proof.
  intro Q. pose proof (CsrIrq.land d st H 57664 295 74 236994 57663 _ _
    ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))
    (tap_bit _ _ H 57663 288 70 ltac:(vm_compute;auto))) as X.
  now rewrite (ReadRoute.bit_value _ _ _ _ X), Q.
Qed.
End Circuit.
Theorem on_trace start env snapshots j b :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 (Z.b2z b) ->
  Done.count (fst (snapshots (S j))) = if b then update (fst (snapshots j)) else 0.
Proof.
  intros L [_ R]. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' [A D]]].
  unfold Done.count. rewrite (RobCursor.capture d _ _ 256600 8 295610 863 518 481 929 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  exact (selected d' _ H' b (eq_trans (A _ _ _ Retire.reset_row) R)).
Qed.
End RobOccupancy.
