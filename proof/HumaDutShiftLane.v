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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
From Huma Require Import HumaDutShiftRef HumaDutShiftBits.
From Huma Require Import HumaDutShiftPack.
From Huma Require Import HumaDutShiftFlip.
Module ShiftLane.
Import ShiftBits ShiftPack ExMulMask ExAluTree StatusBits ExAluLogic.
Record layout:=Layout {base:link; amount:link; signbit:link; high:link; shifted:link;
 before: Z->link; after: Z->link}.
Definition lines (pg start:nat) (ids:list Z) i :=
 L (nth (Z.to_nat i) ids 0) pg (start+Z.to_nat i).
Definition hi p:=bank (fun _=>signbit p).
Definition lo p:=bank (before p).
Definition arg p:=Cat (Pin 32 (plain (high p) 32)) (lo p).
Definition field_at l w i n:=tap_expr n (ReadZero.t l w i).
Definition wired u r p :=
 let ctl:=ctrl u in let x:=out (pa u) in let y:=out (pb u) in
 let low:=field_at x 32 0 16 in
 proper 1 (ct ctl 1) /\ proper 1 (ct ctl 2) /\ proper 1 (ct ctl 19) /\
 proper 1 (ct ctl 20) /\ proper 1 (ct ctl 21) /\
 drives (base p) 32 (VExprCond (test ctl 2) (join 32 16 low low)
   (join 32 16 (op (ExAluAdd.upper r)) low)) /\ atwidth (base p) 32 /\
 drives (amount p) 5 (VExprCond (test ctl 1)
   (join 5 4 (RV.lit 1 0) (field_at y 32 0 4)) (field_at y 32 0 5)) /\ atwidth y 32 /\
 ShiftFlip.wired ctl (base p) 32 (before p) /\
 drives (signbit p) 1 (VExprBinOp VBinLAnd (test ctl 19) (field_at (base p) 32 31 1)) /\
 atwidth (signbit p) 1 /\
 drives (high p) 32 (VExprCond (test ctl 20) (expr (lo p)) (expr (hi p))) /\
 drives (shifted p) 64 (VExprBinOp VBinShr (expr (arg p)) (op (amount p))) /\
 valid (arg p) /\ valid (hi p) /\ atwidth (shifted p) 64 /\
 ShiftFlip.wired ctl (shifted p) 64 (after p).
End ShiftLane.
