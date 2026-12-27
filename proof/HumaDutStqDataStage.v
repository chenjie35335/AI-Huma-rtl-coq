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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataSource HumaDutLoadAddress.
Import StqDataRows StqDataSource LoadLogic.
Module StqDataStage.
(* A 257-bit execution register is lowered into individual flops. Both
   paths use concatenations whose boundaries cut across the rs2 field. *)
Inductive group := Zero (w:Z) | Field (w:Z) (t:tap) | Pair (a b:group).
Fixpoint len g :=
  match g with Zero w | Field w _ => w | Pair a b => len a + len b end.
Fixpoint rhs g :=
  match g with
  | Zero w => RV.lit w 0
  | Field w t => tap_expr w t
  | Pair a b => join (len g) (len b) (rhs a) (rhs b)
  end.
Fixpoint contents st g :=
  match g with
  | Zero _ => 0
  | Field w t => pick st w t
  | Pair a b => parts (contents st a) (contents st b) (len a) (len b)
  end.
Fixpoint ok g :=
  match g with
  | Zero w => 0 < w
  | Field w t => 0 < w /\ proper w t
  | Pair a b => 0 < len a /\ 0 < len b < 2^32 /\ ok a /\ ok b
  end.
Lemma eval_group d st g : observed d st -> ok g ->
  good d st (len g) (rhs g) (contents st g).
Proof.
  intro H. induction g as [w|w t|a A b B];intro P;cbn [len rhs contents].
  - split;[split;[lia|apply Z.pow_pos_nonneg;change (0 < w) in P;lia]|reflexivity].
  - exact (good_tap _ _ H _ _ (proj1 P) (proj2 P)).
  - destruct P as (U & V & X & Y).
    exact (LoadAddress.combine _ _ _ _ _ _ _ _ U V (A X) (B Y)).
Qed.
Record port := Port { tag:execution; first:Z; advance:pin; uop:pin; arg1:pin; arg2:pin;
  picked:pin; recovered:pin; next:pin }.
Definition p0 := Port ex0 236500 (Pin 53090 510 971) (Pin 31317 247 114) (Pin 332423 650 802)
  (Pin 331090 650 820) (Pin 53094 651 542) (Pin 53095 743 676) (Pin 329291 744 756).
Definition p1 := Port ex1 236529 (Pin 53111 510 1005) (Pin 31374 268 382) (Pin 332341 650 803)
  (Pin 331042 650 821) (Pin 53115 651 543) (Pin 53116 743 677) (Pin 329275 744 757).
Definition p2 := Port ex2 236587 (Pin 53132 510 1038) (Pin 31431 285 98) (Pin 332286 650 804)
  (Pin 330989 650 822) (Pin 53136 651 544) (Pin 53137 743 678) (Pin 329269 744 758).
Definition plain w p := Field w (Tap (id p) w None (pg p) (ix p)).
Definition part p b o w := Field w (read_field p b o).
Definition issue p :=
  let a := part (uop p) 165 in
  Pair (Zero 66)
    (Pair (Pair (Pair (a 158 7) (plain 32 (arg1 p))) (Pair (plain 32 (arg2 p)) (Zero 3)))
          (Pair (Pair (a 131 6) (a 125 3)) (Pair (a 38 82) (a 0 26)))).
Definition previous p n w :=
  let k := first p + n in Field w (Tap k w None 849 (Z.to_nat (k-235972))).
Definition hold p :=
  let f := previous p in
  Pair (Pair (Pair (Pair (f 18 32) (f 10 1)) (Pair (f 8 1) (f 9 32)))
       (Pair (Pair (Pair (f 3 7) (f 23 32)) (Pair (f 25 32) (f 4 1)))
             (Pair (Pair (f 5 1) (f 6 1)) (Pair (f 7 6) (f 14 1)))))
    (Pair (Pair (Pair (Pair (f 2 1) (f 21 1)) (Pair (f 22 1) (f 24 1)))
                 (Pair (Pair (f 15 1) (f 11 3)) (Pair (f 12 7) (f 13 32))))
          (Pair (Pair (Pair (f 0 5) (f 1 32)) (Pair (f 20 7) (f 27 6)))
                (Pair (Pair (f 26 1) (f 16 6)) (Pair (f 19 1) (f 17 5))))).
Definition packet p := Pair (part (picked p) 257 58 199)
  (Pair (plain 32 (recovered p)) (part (picked p) 257 0 26)).
Definition cert p :=
  let a := rs2_id (tag p) in
  id a = first p + 25 /\ at_pin (advance p) 1 /\ at_pin (next p) 257 /\
  ok (issue p) /\ ok (hold p) /\ ok (packet p) /\
  drives (picked p) 257 (VExprCond (ref (advance p)) (rhs (issue p)) (rhs (hold p))) /\
  drives (next p) 257 (VExprCond (node 2) (rhs (packet p)) (RV.lit 257 0)) /\
  row_at cells (pg a) (ix a) = Some (RV.Eqn (id a) 32 true None
    (RV.resize 32 (slice (next p) 257 120 32))).
End StqDataStage.
