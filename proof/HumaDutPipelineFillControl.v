From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

Import ArbBus.
From Huma Require Import HumaDutPipelineFillMshr.
Import PipelineFillMshr.

Module PipelineFillControl.
Definition active:=p 191912 296 628.
Definition ok1:=p 185769 279 631.
Definition ok2:=p 185771 286 138.
Definition ok3:=p 185773 287 208.
Definition heldff:=p 285696 300 285.
Definition idff:=p 285658 130 310.
Definition validff:=p 285700 466 617.
Lemma design:
 drives ok1 1 (la (op ok) (op fill)) /\
 drives ok2 1 (la (op ok1) (node 185770)) /\
 drives ok3 1 (la (op ok2) (node 185772)) /\
 drives finished 1 (la (op ok3) (node 185774)) /\
 atwidth (p 185770 130 309) 1 /\ atwidth (p 185772 16 139) 1 /\ atwidth (p 185774 111 484) 1 /\
 drives (p 191911 295 318) 1 (inv finished) /\ drives active 1 (la (op fill) (node 191911)) /\
 drives heldff 1 (VExprCond (node 2) (op active) (RV.lit 1 0)) /\
 drives idff 3 (VExprCond (op take_h) (op req) (op held_id)) /\
 drives validff 8 (VExprCond (node 2) (expr (group survivor)) (RV.lit 8 0)) /\
 Capture.ff 1 (direct held_v 1) (direct heldff 1) /\
 Capture.ff 3 (direct held_id 3) (direct idff 3) /\
 Capture.ff 8 (direct table 8) (direct validff 8).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillControl.
