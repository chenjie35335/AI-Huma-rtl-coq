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

From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineFillAckPins.
Import PipelineFillAckPins.

Module PipelineFillUp.
Definition dis:=p 276968 501 526.
Definition next:=p 276893 779 677.
Definition low:=p 276892 779 678.
Definition latch:=p 276786 779 1090.
Definition v:=p 268537 871 1274.
Definition line:=p 281116 286 270.
Definition data:=p 281117 286 271.
Definition grant:=p 194607 779 194.
Definition space:=p 194606 502 214.
Definition high:=join 45 19 (op line) (RV.lit 19 2016).
Definition bytes:=join 576 64 (op data) (RV.lit 64 (2^64-1)).
Definition pkt:=join 622 621 (RV.lit 1 1) (join 621 576 high bytes).
Lemma wires:
 proper 1 (t dis 1244 1243) /\ proper 622 (t dis 1244 622) /\
 atwidth line 26 /\ atwidth data 512 /\ atwidth low 622 /\
 drives space 1 (VExprUniOp VUniNot (tap_expr 1 (t dis 1244 1243))) /\
 drives grant 1 (la (op space) (op pass)) /\
 drives next 622 (VExprCond (op grant) pkt (tap_expr 622 (t dis 1244 622))) /\
 drives latch 1244 (VExprCond (node 2) (join 1244 622 (op next) (op low)) (RV.lit 1244 0)) /\
 Capture.ff 1 (direct v 1) (t latch 1244 1243).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillUp.
