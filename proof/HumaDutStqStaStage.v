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
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqDataReg
  HumaDutStqStaRows HumaDutStqStaMux HumaDutRetire.
Import StqDataRows StqDataStage StqStaRows.
Module StqStaStage.
Record port := Port { source:StqStaRows.lane; first:Z; advance:pin; uop:pin; arg1:pin; arg2:pin;
  picked:pin; recovered:pin; next:pin }.
Definition p0 := Port s0 236413 (Pin 53029 510 871) (Pin 27109 395 35) (Pin 332858 650 799) (Pin 331216 650 817) (Pin 53033 651 539) (Pin 53034 743 673) (Pin 329504 744 753).
Definition p1 := Port s1 236442 (Pin 53049 510 905) (Pin 27267 418 94) (Pin 332790 650 800) (Pin 331176 650 818) (Pin 53053 651 540) (Pin 53054 743 674) (Pin 329498 744 754).
Definition p2 := Port s2 236471 (Pin 53069 510 938) (Pin 27424 440 41) (Pin 332564 650 801) (Pin 331130 650 819) (Pin 53073 651 541) (Pin 53074 743 675) (Pin 329296 744 755).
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
Definition member_port p := In p [p0;p1;p2].
Definition flop p n := let k:=first p+n in Pin k 849 (Z.to_nat (k-235972)).
Definition saved p n o w :=
  let a:=flop p n in row_at cells (pg a) (ix a) = Some (RV.Eqn (id a) w true None
    (RV.resize w (slice (next p) 257 o w))).
Definition cert p :=
  at_pin (advance p) 1 /\ at_pin (next p) 257 /\
  StqDataStage.ok (issue p) /\ StqDataStage.ok (hold p) /\ StqDataStage.ok (packet p) /\
  drives (picked p) 257 (VExprCond (ref (advance p)) (rhs (issue p)) (rhs (hold p))) /\
  drives (next p) 257 (VExprCond (node 2) (rhs (packet p)) (RV.lit 257 0)) /\
  saved p 23 152 32 /\ saved p 13 63 32 /\ saved p 11 102 3 /\
  saved p 27 13 6 /\ saved p 20 19 7 /\ saved p 19 5 1 /\
  at_pin (flop p 23) 32 /\ at_pin (flop p 13) 32 /\
  drives (operand_id (src (source p))) 32
    (VExprBinOp VBinAdd (ref (flop p 23)) (ref (flop p 13))).
End StqStaStage.
