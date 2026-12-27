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
From Huma Require Import HumaDutPtwNextLineMask.
Module PtwLineArray.
Import ArbBus.
Definition port k w := if k <? 261810
  then Tap k w None 866 (Z.to_nat (k-260563))
  else Tap k w None 867 (Z.to_nat (k-261810)).
Fixpoint tree (w:Z) (e:RV.expr) :=
  match e with
  | VExprId k => Wire w (port k w)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l)
      (VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex _ n))))) r =>
      Cat (tree (w-n) l) (tree n r)
  | _ => Zero 0 end.
Definition entries := Eval vm_compute in
  match row_at cells 400 36 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprCond _ _ e)) _)) => tree 3840 e
  | _=>Zero 0 end.
Fixpoint copies (n:nat) :=
  match n with
  | O => Wire 60 (Tap 329872 122 (Some 1) 391 751)
  | S m => Cat (copies m) (copies m) end.
Definition fan := copies 6.
Definition decoded p :=
  match nth_error cells p with Some s=>RV.decode s | _=>None end.
Definition at_page (a:option (list RV.equation)) n :=
  match a with Some r=>nth_error r n|_=>None end.
Definition cached a b p n :=
  if Nat.eqb p 866 then at_page a n else if Nat.eqb p 867 then at_page b n else row_at cells p n.
Lemma cache p n : cached (decoded 866) (decoded 867) p n=row_at cells p n.
Proof.
  unfold cached. destruct (Nat.eqb_spec p 866) as [->|];[|destruct (Nat.eqb_spec p 867) as [->|];[|reflexivity]];
    unfold row_at,at_page,decoded;destruct (nth_error cells _);reflexivity.
Qed.
Fixpoint validb a c b :=
  match b with
  | Wire w t =>
    match Bus.offset t, cached a c (Bus.page t) (Bus.index t) with
    | None, Some (RV.Eqn k n _ None _) =>
      (0<?w) && (Bus.size t=?w) && (k=?Bus.key t) && (n=?Bus.size t)
    | _,_=>false end
  | Cat x y=>validb a c x && validb a c y && (0<?width x) && (0<?width y) && (width y<?2^32)
  | _=>false end.
Lemma sound b : validb (decoded 866) (decoded 867) b=true -> valid b.
Proof.
  induction b as [w|w t|x X y Y];[discriminate| |].
  - cbn [validb valid]. rewrite cache. unfold Bus.proper,located.
    destruct (Bus.offset t);[discriminate|].
    destruct (row_at cells (Bus.page t) (Bus.index t)) as [[k n _ addr _]|];[|discriminate].
    destruct addr;[discriminate|]. rewrite !andb_true_iff,!Z.eqb_eq,Z.ltb_lt. tauto.
  - cbn [validb valid]. rewrite !andb_true_iff,!Z.ltb_lt. tauto.
Qed.
Lemma memory : valid entries /\ width entries=3840.
Proof. split;[apply sound|];vm_compute;reflexivity. Qed.
Lemma source : valid fan /\ width fan=3840.
Proof.
  assert (V:forall n,(n<=6)%nat -> valid (copies n) /\ width (copies n)=60*2^Z.of_nat n).
  { induction n as [|n IH];intro N.
    - vm_compute;repeat constructor;discriminate.
    - destruct (IH ltac:(lia)) as [A B]. cbn [copies valid width].
      rewrite B,Nat2Z.inj_succ,Z.pow_succ_r by lia.
      assert (0<2^Z.of_nat n<=2^6) by (split;[apply Z.pow_pos_nonneg|apply Z.pow_le_mono_r];lia).
      repeat split;try exact A;lia. }
  exact (V 6%nat ltac:(lia)).
Qed.
Definition write_bus := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node 159331) (expr fan))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node 159331)) (expr entries)).
Lemma circuit : row_at cells 394 0 = Some (assignment 159333 3840 write_bus).
Proof. vm_compute. reflexivity. Qed.
Lemma latch : row_at cells 400 36 =
  Some (assignment 330363 3840 (VExprCond (node 159325) (node 159333) (expr entries))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque entries fan.
Definition enabled st := LoadLogic.flag st 159325.
Definition updated st := Z.lor (Z.land (PtwLineMask.mask st) (val st fan))
  (Z.land (2^3840-1-PtwLineMask.mask st) (val st entries)).
Definition data st := if enabled st then updated st else val st entries.
Theorem bus_value d st (H:observed d st) : word st 330363 = data st.
Proof.
  pose proof (evaluate _ _ _ H (proj1 memory)) as C. rewrite (proj2 memory) in C.
  pose proof (good_tap _ _ H 3840 (Tap 159331 3840 None 110 166) ltac:(lia) ltac:(vm_compute;auto)) as M.
  change (good d st 3840 (node 159331) (PtwLineMask.mask st)) in M.
  pose proof (evaluate _ _ _ H (proj1 source)) as D. rewrite (proj2 source) in D.
  assert (W:0<3840) by lia.
  pose proof (wiring _ _ H _ _ _ _ _ _ circuit ltac:(lia)
    (set_bits _ _ 3840 W _ _ _ _ (clear_bits _ _ 3840 W _ _ _ _ M D)
      (clear_bits _ _ 3840 W _ _ _ _ (invert _ _ 3840 _ _ M) C))) as B.
  exact (same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ latch ltac:(lia)
    (LoadLogic.tap_bit d st H 159325 393 174 ltac:(vm_compute;auto)) B C)).
Qed.
End PtwLineArray.
