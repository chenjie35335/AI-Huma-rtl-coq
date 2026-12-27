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
From Huma Require Import HumaDutRobDoneHead HumaDutInput HumaDutRetire.
Module RobCursor.
Definition head st := word st 260315.
Definition valid st :=
  0 <= head st < 128 /\
  word st 260313 = 2^(head st mod 8) /\
  word st 260314 = 2^(head st / 8) /\
  word st 260319 = 2^(head st mod 8)-1.
Lemma head_value d st (x:bool) : observed d st -> PhysicalGuard.read d st 2 x ->
  word st 295613 = if x then word st 295628 else 0.
Proof.
  intros H X.
  pose proof (good_tap d st H 7 (Tap 295628 7 None 343 154) ltac:(lia)
    ltac:(vm_compute;auto)) as [B V].
  unfold word at 1. rewrite <- (proj1 (typed _ _ H 346 101 295613 7 ltac:(vm_compute;auto))).
  rewrite (RobHead.g d st H 295613 346 101 7 (node 295628) 0 x _
    ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) B V). reflexivity.
Qed.
Lemma capture d st next k w x p n q r :
  observed d st -> DutEdge.updates d st next ->
  row_at cells p n = Some (EdgeRetire.register k w x) -> located q r x w -> 0<w ->
  word next k = word st x.
Proof.
  intros H U A L W. unfold word. now rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H U A L W).
Qed.
Lemma good_head d st : observed d st -> 0 <= word st 295628 < 128.
Proof.
  intro H. exact (proj1 (good_tap _ _ H 7 (Tap 295628 7 None 343 154) ltac:(lia)
    ltac:(vm_compute;auto))).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) -> valid (fst (snapshots (S j))).
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d' [H' [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (T : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct T as [b ->].
  assert (R:PhysicalGuard.read d' (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) Z).
  unfold valid,head.
  rewrite (capture _ _ _ 260315 7 295613 865 1256 346 101 H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (capture _ _ _ 260313 8 295605 865 1254 348 257 H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (capture _ _ _ 260314 16 295607 865 1255 348 250 H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)),
    (capture _ _ _ 260319 8 295606 865 1260 359 102 H U ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
  rewrite (head_value _ _ _ H' R), (RobHead.bank _ _ H' _ R),
    (RobHead.line _ _ H' _ R), (RobHead.above _ _ H' _ R).
  destruct b; [|vm_compute;repeat constructor;discriminate].
  set (h := word (fst (snapshots j)) 295628).
  change (0<=h<128 /\ 2^bitSlice h 0 3 = 2^(h mod 8) /\
    2^bitSlice h 3 7 = 2^(h/8) /\ 2^bitSlice h 0 3 - 1 = 2^(h mod 8)-1).
  assert (J:0<=h<128) by exact (good_head _ _ H).
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r.
  change (0<=h<128 /\ 2^(h mod 8) = 2^(h mod 8) /\
    2^((h/8) mod 16) = 2^(h/8) /\ 2^(h mod 8) - 1 = 2^(h mod 8)-1).
  rewrite (Z.mod_small (h/8) 16) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia). auto.
Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  valid (fst (snapshots j)).
Proof.
  intros L [_ [R _]]. destruct j as [|j].
  - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ R Z).
  - exact (on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)).
Qed.
End RobCursor.
