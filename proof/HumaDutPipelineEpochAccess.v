From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutBus.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadPort HumaDutExMulCapture HumaDutCapture
 HumaDutPipelineWriteReq HumaDutNpcDeepLdIqLsuStage.
Import ExMulCapture NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray.
Module PipelineEpochAccess.
Import PipelineEpochArray.
Record port:=P { inv:link;guard:link;shifted:link;inner:link;fill1:link;fill2:link;storage:link }.
Definition pins (i:nat):=match i with
 |14%nat=>P (L 114393 541 472) (L 114394 553 87) (L 114396 806 665) (L 114397 806 695) (L 362602 0 298) (L 362603 0 299) (L 245567 855 716)
 |15%nat=>P (L 114399 542 58) (L 114400 556 100) (L 114401 806 666) (L 114402 806 696) (L 362604 0 300) (L 362605 0 301) (L 245578 855 727)
 |16%nat=>P (L 114404 542 416) (L 114405 558 208) (L 114407 806 667) (L 114408 806 697) (L 362606 0 302) (L 362607 0 303) (L 245589 855 738)
 |_=>P (L 114410 542 775) (L 114411 561 208) (L 114412 806 668) (L 114413 806 698) (L 362608 0 304) (L 362609 0 305) (L 245600 855 749)
 end.
Definition idx_expr r:=VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (tap_expr 6 (entry r)))).
Definition shift k :=VExprBinOp VBinShr (ArbBus.expr bank) (VExprBinOp VBinMul (low k 6) (RV.num 4)).
Definition out_pin i:=PipelineWriteReq.extra (PipelineWriteReq.row i).
Definition layout i:=let p:=pins i in let r:=line1 i in
 proper 6 (entry r) /\ drives (inv p) 7 (idx_expr r) /\
 drives (guard p) 1 (ExLoadPort.legal_index (id (inv p))) /\
 drives (shifted p) 4 (shift (id (inv p))) /\
 drives (inner p) 4 (VExprCond (op (guard p)) (op (shifted p)) (op (fill1 p))) /\
 drives (out_pin i) 4 (VExprCond (ExLoadPort.high (id (inv p))) (op (inner p)) (op (fill2 p))) /\
 ExLoadPort.filler (fill1 p) /\ ExLoadPort.filler (fill2 p) /\
 Capture.ff 4 (direct (storage p) 4) (direct (out_pin i) 4).
Lemma checked i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
End PipelineEpochAccess.
