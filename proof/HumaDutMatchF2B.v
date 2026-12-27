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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic HumaDutStqPack HumaDutLoadCore HumaDutLoadAddress.
Import StqPack MatchFtq LoadLogic MatchFtqBus.
Module MatchF2B.
Definition queue := Eval vm_compute in
  match row_at cells 64 62 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    reify (bank 846) (bank 847) e
  | _ => Leaf 0 0 end.
Lemma registers : ok queue.
Proof. vm_compute;reflexivity. Qed.
Lemma total : size queue = 3576.
Proof. vm_compute;reflexivity. Qed.
Definition start q := (7-q)*447.
Definition entry st q := Z.shiftr (pack st queue mod 2^3576) (start q) mod 2^447.
Definition enabled st := flag st 158771.
Definition mask st := word st 177180.
Definition payload st := word st 177195.
Fixpoint fanout (n:nat) := match n with O=>node 177195 | S m =>
  join (width n) (width m) (fanout m) (fanout m) end.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 177180) (fanout 3))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 177180)) (expr queue)).
Lemma circuit : row_at cells 116 364 = Some (assignment 177181 3576 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 131 137 =
  Some (assignment 329273 3576 (VExprCond (node 158771) (node 177181) (expr queue))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque queue.
Definition updated st := Z.lor (Z.land (mask st) (copies (payload st) 3))
  (Z.land (2^3576-1-mask st) (pack st queue)).
Definition data st := if enabled st then updated st else pack st queue.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma outputs n : width n < 2^32 ->
  G (width n) (fanout n) (copies (payload st) n).
Proof.
  assert (P:forall n, 0 < width n) by (intro m;induction m;cbn [width];lia).
  induction n;cbn [width fanout copies];intro W.
  - exact (good_tap _ _ H 447 (Tap 177195 447 None 105 691) ltac:(lia) ltac:(vm_compute;auto)).
  - specialize (P n). specialize (IHn ltac:(lia)).
    exact (LoadAddress.combine d st (width n) (width n) _ _ _ _ P ltac:(lia) IHn IHn).
Qed.
Local Notation V := (good d st 3576).
Theorem bus : word st 329273 = data st.
Proof.
  pose proof (contents d st H _ registers) as C. rewrite total in C.
  pose proof (good_tap _ _ H 3576 (Tap 177180 3576 None 110 470) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (V (node 177180) (mask st)) in M.
  pose proof (outputs 3 ltac:(vm_compute;reflexivity)) as D.
  assert (W:0<3576) by lia.
  pose proof (wiring d st H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits d st 3576 W _ _ _ _ (clear_bits d st 3576 W _ _ _ _ M D) (clear_bits d st 3576 W _ _ _ _ (invert d st 3576 _ _ M) C))) as B.
  exact (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (tap_bit d st H 158771 129 826 ltac:(vm_compute;auto)) B C)).
Qed.
End Check.
End MatchF2B.
