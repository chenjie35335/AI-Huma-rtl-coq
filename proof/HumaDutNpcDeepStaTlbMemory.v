From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus Select.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutLoadCore.

From Huma Require Import HumaDutNpcDeepStaTlbMask HumaDutNpcBankCheck.
Module NpcDeepStaTlbMemory.
Import ArbBus.
Definition port k w:=if k<?235972 then Tap k w None 848 (Z.to_nat(k-234641)) else Tap k w None 849 (Z.to_nat(k-235972)).
Fixpoint tree (w:Z) (e:RV.expr) :=
  match e with
  | VExprId k => Wire w (port k w)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l)
      (VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex _ n))))) r =>
      Cat (tree (w-n) l) (tree n r)
  | _ => Zero 0 end.
Definition entries := Eval vm_compute in
  match row_at cells 807 438 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprCond _ _ e)) _)) => tree 3840 e
  | _=>Zero 0 end.
Fixpoint copies (n:nat) :=
  match n with
  | O => Wire 60 (Tap 284384 122 (Some 1) 807 378)
  | S m => Cat (copies m) (copies m) end.
Definition fan := copies 6.

Definition pages:=Eval vm_compute in map (fun n=>(Nat.eqb n 848 || Nat.eqb n 849 || Nat.eqb n 807)%bool) (seq 0 850).
Lemma memory:valid entries /\ width entries=3840.
Proof. split;[apply (NpcBankCheck.bus_ok pages)|];vm_compute;reflexivity. Qed.
Lemma source:valid fan /\ width fan=3840.
Proof. split;[apply (NpcBankCheck.bus_ok pages)|];vm_compute;reflexivity. Qed.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 90026) (expr fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 90026)) (expr entries)).
Lemma circuit : row_at cells 807 401 = Some (assignment 90027 3840 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 807 438 =
  Some (assignment 295591 3840 (VExprCond (node 90018) (node 90027) (expr entries))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque entries fan.
Definition enabled st := LoadLogic.flag st 90018.
Definition updated st := Z.lor (Z.land (NpcDeepStaTlbMask.mask st) (val st fan))
  (Z.land (2^3840-1-NpcDeepStaTlbMask.mask st) (val st entries)).
Definition data st := if enabled st then updated st else val st entries.
Theorem bus_value d st (H:observed d st) : word st 295591 = data st.
Proof.
  pose proof (evaluate _ _ _ H (proj1 memory)) as C. rewrite (proj2 memory) in C.
  pose proof (good_tap _ _ H 3840 (Tap 90026 3840 None 108 101) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 3840 (node 90026) (NpcDeepStaTlbMask.mask st)) in M.
  pose proof (evaluate _ _ _ H (proj1 source)) as D. rewrite (proj2 source) in D.
  assert (W:0<3840) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 3840 W _ _ _ _ (clear_bits _ _ 3840 W _ _ _ _ M D)
      (clear_bits _ _ 3840 W _ _ _ _ (invert _ _ 3840 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 90018 807 400 ltac:(vm_compute;auto)) B C)).
Qed.
End NpcDeepStaTlbMemory.
