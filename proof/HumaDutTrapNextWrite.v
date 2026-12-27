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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
Module TrapNextWrite.
Import TrapNext.
Local Open Scope Z_scope.
Definition machine_mask :=
  (join 32 17
    (join 15 4
    (join 11 2
    (join 9 8 (node 57281) (RV.lit 8 0))
    (join 2 1 (node 57281) (node 57281)))
    (join 4 2
    (join 2 1 (node 57281) (node 57281))
    (join 2 1 (node 57281) (node 57281))))
    (join 17 8
    (join 9 5
    (join 4 2
    (join 2 1 (node 57281) (node 57281))
    (join 2 1 (node 57281) (node 57281)))
    (join 5 3
    (join 2 1 (node 57281) (node 57281))
    (join 3 1 (RV.lit 2 0) (node 57281))))
    (join 8 4
    (join 4 2
    (join 2 1 (node 57281) (RV.lit 1 0))
    (join 2 1 (node 57281) (node 57281)))
    (join 4 2
    (join 2 1 (node 57281) (RV.lit 1 0))
    (join 2 1 (node 57281) (node 57281)))))).
Definition supervisor_mask :=
  (join 32 31 (node 57304)
    (join 31 13
    (join 18 4
    (join 14 2
    (join 12 1 (RV.lit 11 0) (node 57304))
    (join 2 1 (node 57304) (RV.lit 1 0)))
    (join 4 2
    (join 2 1 (node 57304) (node 57304))
    (join 2 1 (node 57304) (node 57304))))
    (join 13 5
    (join 8 3
    (join 5 1 (RV.lit 4 0) (node 57304))
    (join 3 1 (RV.lit 2 0) (node 57304)))
    (join 5 2
    (join 3 2 (node 57304) (RV.lit 2 0))
    (join 2 1 (node 57304) (node 57304)))))).
Definition allow st := CsrReadonly.write st 0x300 = true -> safe (word st 323818).
Definition mask_val (m:bool) := if m then 0x807ff9bb else 0x800de133.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Local Notation B := (PhysicalGuard.read d old).
Lemma combine k p n e f x y :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr e f)) ->
  G e x -> G f y -> G (node k) (Z.lor x y).
Proof.
  intros T [X Xv] [Y Yv]. apply (CsrWrite.drive _ _ H _ _ _ _ _ T (ArbMerge.bound _ _ X Y)).
  unfold ev in *. cbn [evalExpr]. rewrite Xv,Yv.
  change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 (Z.lor x y)).
  rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma masks m : B 57281 m -> B 57304 (negb m) ->
  G (node 57376) (mask_val m).
Proof.
  intros A C. apply (CsrWrite.drive _ _ H 57376 309 63
    (VExprBinOp VBinBOr machine_mask supervisor_mask) _ ltac:(vm_compute;reflexivity)).
  - destruct m;unfold mask_val;lia.
  - unfold ev,machine_mask,supervisor_mask,join,RV.cast,node. cbn [evalExpr].
    unfold PhysicalGuard.read in A,C. rewrite A,C. destruct m;reflexivity.
Qed.
Lemma data_gate k n g b x :
  row_at cells 309 n = Some (assignment k 32 (VExprBinOp VBinBAnd (node 323818) (mask32 g))) ->
  B g b -> G (node 323818) x -> G (node k) (if b then x else 0).
Proof.
  intros T B0 V. destruct b.
  - exact (pass_mask _ _ H _ _ _ _ _ _ T V (all_bits d old g B0)).
  - apply (clear_mask _ _ H _ _ _ _ _ _ T V). unfold ev,mask32,EdgeRetire.twice,join,RV.cast,node.
    cbn [evalExpr]. unfold PhysicalGuard.read in B0. rewrite B0. reflexivity.
Qed.
Lemma data m : B 57281 m -> B 57304 (negb m) ->
  G (node 57378) (word old 323818).
Proof.
  intros A C.
  pose proof (PhysicalPc.get d old H 323818 32 198 9 ltac:(vm_compute;auto)) as W.
  pose proof (data_gate 57374 34 57281 _ _ ltac:(vm_compute;reflexivity) A W) as X.
  pose proof (data_gate 57377 64 57304 _ _ ltac:(vm_compute;reflexivity) C W) as Y.
  apply (StatusGate.union d old H 57378 316 19 57374 57377 _ _ _ ltac:(vm_compute;reflexivity) X Y).
  destruct m;[left|right];split;reflexivity.
Qed.
Definition merge m x y :=
  Z.lor (band x (inv32 (mask_val m))) (band y (mask_val m)).
Lemma merge_safe m x y : safe (if m:bool then y else x) -> safe (merge m x y).
Proof.
  unfold merge,safe,band. rewrite !Z.lor_spec, !Z.land_spec, !Z.mod_pow2_bits_low by lia.
  destruct m.
  - change (safe y -> (Z.testbit x 12 && false || Z.testbit y 12 && true = true ->
                         Z.testbit x 11 && false || Z.testbit y 11 && true = true)).
    rewrite !andb_false_r,!andb_true_r,!orb_false_l. trivial.
  - change (safe x -> (Z.testbit x 12 && true || Z.testbit y 12 && false = true ->
                         Z.testbit x 11 && true || Z.testbit y 11 && false = true)).
    rewrite !andb_false_r,!andb_true_r,!orb_false_r. trivial.
Qed.
Lemma merged m : B 57281 m -> B 57304 (negb m) ->
  word old 57382 = merge m (word old 235490) (word old 323818).
Proof.
  intros A C. destruct (masks m A C) as [N M].
  assert (L : rd d old 57379 = value 32 (inv32 (mask_val m))).
  { apply (compute _ _ H 57379 32 316 18 (VExprUniOp VUniNeg (RV.resize 32 (node 57376))) _
      ltac:(vm_compute;reflexivity)).
    apply resize_same;[lia|unfold inv32;lia|].
    pose proof (resize_same d old 32 (node 57376) _ ltac:(lia) N M) as K.
    unfold ev in *. cbn [evalExpr]. rewrite K. reflexivity. }
  pose proof (IrqEnabled.both d old 57380 322 725 (node 235490) (node 57379) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))) L) as Q.
  pose proof (IrqEnabled.both d old 57381 322 726 (node 57378) (node 57376) _ _ H
    ltac:(vm_compute;reflexivity) (proj2 (data m A C)) M) as W.
  exact (CsrWrite.same d old _ _ (combine 57382 325 175 (node 57380) (node 57381) _ _
    ltac:(vm_compute;reflexivity) Q W)).
Qed.
Lemma decoded : valid old -> allow old -> write_ok old.
Proof.
  intros [_ Q] W E.
  pose proof (CsrNormalInject.gate d old H 57281 239 57280 942 0x300
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (CsrNormalInject.gate d old H 57304 250 57303 953 0x100
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or d old H 57375 309 62 57281 57304 _ _
    ltac:(vm_compute;reflexivity) A C)) as F.
  rewrite E in F.
  assert (R : CsrReadonly.write old 0x100 = negb (CsrReadonly.write old 0x300)).
  { destruct (CsrReadonly.write old 0x300) eqn:T;[|symmetry;exact F].
    unfold CsrReadonly.write in *. apply andb_true_iff in T as [_ T]. apply Z.eqb_eq in T.
    rewrite T;apply andb_false_r. }
  rewrite R in C. rewrite (merged _ A C). apply merge_safe.
  destruct (CsrReadonly.write old 0x300) eqn:P;[exact (W P)|exact Q].
Qed.
End Circuit.
Definition allowed env (s:nat -> IFF) j :=
  forall k, (k<j)%nat -> DutTrace.signal (env k) reset_n_id 1 1 -> allow (fst (s k)).
Lemma prefix start env snapshots j :
  DutTrace.legal start env snapshots j ->
  allowed env snapshots j -> prefix_ok env snapshots j.
Proof.
  induction j as [|j IH]; intros L A k K R;[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as O.
  assert (W:prefix_ok env snapshots j).
  { apply (IH O). intros n N. apply A;lia. }
  destruct (Nat.lt_ge_cases k j);[apply W;assumption|].
  assert (k=j) by lia. subst k.
  destruct (Frame.at_edge _ _ _ _ O) as [d D].
  apply (decoded _ _ D);[|exact (A j K R)].
  destruct j as [|j];[|exact (reachable _ _ _ _ O W)].
  destruct O as (m & ins & outs & rows & M & I & P & V & B & X & _).
  discriminate (Retire.unique _ _ _ _ _ R X).
Qed.
Theorem diagnostic start env snapshots j :
  DutTrace.legal start env snapshots j ->
  allowed env snapshots j ->
  let st := fst (snapshots j) in
  DutTrace.guarded st (nth 113 assert_ports (0,0)) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> xret_fault st = false).
Proof.
  intros L A. exact (TrapNext.diagnostic _ _ _ _ L (prefix _ _ _ _ L A)).
Qed.
End TrapNextWrite.
