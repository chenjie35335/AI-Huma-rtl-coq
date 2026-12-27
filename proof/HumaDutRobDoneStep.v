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
From Huma Require Import HumaDutRobDoneCursor HumaDutRobDoneSpan HumaDutRobDoneAdvance
 HumaDutWbBase HumaDutInput HumaDutRetire.
Module RobHeadStep.
Import RobCursor RobAdvance.
Definition moved st := (head st + Z.of_nat (RobSpan.count st)) mod 128.
Definition update st := if flag st 89879 then 0 else moved st.
Lemma moved_low st : bitSlice (total st (RobSpan.count st)) 0 7 = moved st.
Proof.
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r.
  unfold total,ext,moved.
  set (n:= Z.of_nat (RobSpan.count st)).
  change (((word st 260316 * 128 + head st + n) mod 256) mod 128 =
     (head st + n) mod 128).
  rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 2;reflexivity).
  rewrite <- Z.add_assoc, Z.add_comm. apply Z.mod_add;lia.
Qed.
Lemma head_d d st : observed d st -> word st 295628 = update st.
Proof.
  intro H. destruct (chain _ _ H) as [_ A].
  pose proof (WbBase.observed_pin d st 295631 8 _ A) as R.
  pose proof (good_tap d st H 7 (Tap 295631 8 (Some 0) 339 317) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as V.
  pose proof (mux d st H 295628 343 154 7 89879 (RV.lit 7 0)
    (tap_expr 7 (Tap 295631 8 (Some 0) 339 317)) _ 0 _ ltac:(vm_compute;reflexivity)
    ltac:(lia) (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) V) as M.
  pose proof (WbBase.observed_pin d st 295628 7 _ (proj2 M)) as N.
  unfold word at 1. rewrite N. unfold update.
  change ((if flag st 89879 then 0 else bitSlice (word st 295631) 0 7) =
    if flag st 89879 then 0 else moved st).
  rewrite <- moved_low. unfold word at 1. rewrite R. reflexivity.
Qed.
Theorem on_trace start env snapshots j b :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 (Z.b2z b) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  head next = (if b then update st else 0) /\
  (RobSpan.count st <= 8)%nat /\
  forall i, EdgeRetire.rob_valid st i = 1 <-> (i<RobSpan.count st)%nat.
Proof.
  intros L [B R] st next. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' [A D]]].
  split; [|exact (RobSpan.spec _ _ H)].
  unfold head. rewrite (RobCursor.capture d st next 260315 7 295613 865 1256 346 101 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  rewrite (head_value d' st b H' (eq_trans (A _ _ _ Retire.reset_row) R)), (head_d d st H).
  reflexivity.
Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) st i ->
  head next = update st /\ (i<RobSpan.count st<=8)%nat.
Proof.
  intros L st next [_ [R M]].
  destruct (on_trace _ _ _ _ true L R) as [A [B F]]. exact (conj A (conj (proj1 (F i) M) B)).
Qed.
End RobHeadStep.
