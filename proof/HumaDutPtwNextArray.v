From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqFan HumaDutWalkNextIqMask HumaDutWalkNextBareGroup
 HumaDutStqPack HumaDutArbBus HumaDutLoadCore.
Import StqPack WalkIq WalkIqMask.
From Huma Require Import HumaDutPtwNextMask.
From Huma Require Import HumaDutExDivZero.
Module PtwArray.
Import ArbBus.
Definition port k := if k <? 234641
  then Tap k 130 None 847 (Z.to_nat (k-233322))
  else Tap k 130 None 848 (Z.to_nat (k-234641)).
Fixpoint tree (e:RV.expr) :=
  match e with
  | VExprId k => Wire 130 (port k)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r => Cat (tree l) (tree r)
  | _ => Zero 0 end.
Definition entries := Eval vm_compute in
  match row_at cells 403 409 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprCond _ _ e)) _)) => tree e
  | _=>Zero 0 end.
Fixpoint copies (n:nat) :=
  match n with
  | O => Wire 130 (Tap 232810 130 None 846 844)
  | S m => Cat (copies m) (copies m) end.
Definition fan := copies 6.
Lemma memory : valid entries /\ width entries=8320.
Proof.
  split.
  - refine (ExDivZero.good _ _ (ExDivZero.prepared
      [(847,map Z.of_nat (seq 1315 4)); (848,map Z.of_nat (seq 0 60))]) _).
    vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Lemma source : valid fan /\ width fan=8320.
Proof.
  assert (V:forall n,(n<=6)%nat -> valid (copies n) /\ width (copies n)=130*2^Z.of_nat n).
  { induction n as [|n IH];intro N.
    - vm_compute;repeat split.
    - destruct (IH ltac:(lia)) as [A B]. cbn [copies valid width].
      rewrite B,Nat2Z.inj_succ,Z.pow_succ_r by lia.
      assert (0<2^Z.of_nat n<=2^6) by (split;[apply Z.pow_pos_nonneg|apply Z.pow_le_mono_r];lia).
      repeat split;try exact A;lia. }
  exact (V 6%nat ltac:(lia)).
Qed.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 177148) (expr fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 177148)) (expr entries)).
Lemma circuit : row_at cells 115 264 = Some (assignment 177149 8320 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 403 409 =
  Some (assignment 329514 8320 (VExprCond (node 177142) (node 177149) (expr entries))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque entries fan.
Definition enabled st := LoadLogic.flag st 177142.
Definition updated st := Z.lor (Z.land (PtwMask.mask st) (val st fan))
  (Z.land (2^8320-1-PtwMask.mask st) (val st entries)).
Definition data st := if enabled st then updated st else val st entries.
Theorem bus_value d st (H:observed d st) : word st 329514 = data st.
Proof.
  pose proof (evaluate _ _ _ H (proj1 memory)) as C. rewrite (proj2 memory) in C.
  pose proof (good_tap _ _ H 8320 (Tap 177148 8320 None 110 167) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 8320 (node 177148) (PtwMask.mask st)) in M.
  pose proof (evaluate _ _ _ H (proj1 source)) as D. rewrite (proj2 source) in D.
  assert (W:0<8320) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 8320 W _ _ _ _ (clear_bits _ _ 8320 W _ _ _ _ M D)
      (clear_bits _ _ 8320 W _ _ _ _ (invert _ _ 8320 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 177142 400 33 ltac:(vm_compute;auto)) B C)).
Qed.
End PtwArray.
