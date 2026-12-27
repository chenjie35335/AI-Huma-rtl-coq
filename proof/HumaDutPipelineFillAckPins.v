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

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadBits.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

From Huma Require Import HumaDutPipelineFillSend.
Import PipelineFillSend.
Module PipelineFillAckPins.
Definition hazard:=p 194413 766 597.
Definition free:=p 194491 767 867.
Definition dc:=p 194492 768 686.
Definition periph:=p 194494 768 687.
Definition pair:=join 2 1 (op periph) (op dc).
Definition invert:=p 194495 775 413.
Definition inc:=p 194496 776 6.
Definition first:=p 194497 777 359.
Definition ready:=p 268545 871 1282.
Definition empty:=p 194500 16 338.
Definition pass:=p 194499 778 615.
Definition start:=p 194501 778 616.
Definition other:=p 194503 778 617.
Definition save:=p 276781 779 199.
Definition latch:=p 277110 779 195.
Lemma arbiter:
 atwidth hazard 1 /\ atwidth periph 1 /\ atwidth ready 1 /\
 drives free 1 (inv hazard) /\ drives dc 1 (la (op launch) (op free)) /\
 drives invert 2 (ExLoadBits.invert (RV.resize 2 pair)) /\
 drives inc 2 (VExprBinOp VBinAdd (op invert) (RV.lit 2 1)) /\
 drives first 2 (ExLoadBits.both pair (op inc)) /\ proper 1 (t first 2 0).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma registers:
 atwidth other 1 /\
 drives empty 1 (inv ready) /\
 drives pass 1 (la (tap_expr 1 (t first 2 0)) (op ready)) /\
 drives start 1 (la (tap_expr 1 (t first 2 0)) (op empty)) /\
 drives save 2 (VExprCond (node 2) (join 2 1 (op pass) (op other)) (RV.lit 2 0)) /\
 drives latch 1 (VExprCond (node 2) (op start) (RV.lit 1 0)) /\
 Capture.ff 1 (direct accepted 1) (t save 2 1) /\
 Capture.ff 1 (direct ready 1) (direct latch 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillAckPins.
