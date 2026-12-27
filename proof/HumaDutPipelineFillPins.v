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

From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

Module PipelineFillPins.
Definition ok:=p 185245 278 766.
Definition dirty:=p 185242 269 708.
Definition room:=p 185256 111 485.
Definition available:=p 191938 106 490.
Definition present:=p 271488 874 236.
Definition saved_line:=p 271486 874 234.
Definition cur:=p 185709 156 770.
Definition same:=p 177695 160 704.
Definition hold:=p 177697 286 136.
Definition snap:=p 177702 162 618.
Definition repeat_:=p 177698 279 614.
Definition open_:=p 177699 286 137.
Definition vff:=p 327400 288 302.
Definition lff:=p 328210 287 203.
Definition take:=p 328214 287 206.
Definition input_line:=p 178002 168 159.
Definition inv (k:link):=VExprUniOp VUniNot (op k).
Lemma status:
 atwidth available 4 /\ atwidth dirty 1 /\ atwidth present 1 /\
 drives room 1 (VExprUniOp VUniOr (op available)) /\
 drives (p 185243 271 18) 1 (inv dirty) /\
 drives (p 185244 277 203) 1 (VExprBinOp VBinLOr (node 185243) (op room)) /\
 drives ok 1 (la (op present) (node 185244)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma incoming:
 atwidth cur 26 /\ atwidth saved_line 26 /\ atwidth fill 1 /\
 drives (p 177693 130 296) 1 (la (op present) (op fill)) /\
 drives (p 177694 159 199) 1 (VExprBinOp VBinEq (op saved_line) (op cur)) /\
 drives same 1 (la (node 177693) (node 177694)) /\
 drives repeat_ 1 (la (op same) (op ok)) /\
 drives open_ 1 (inv repeat_) /\
 drives (p 177696 279 613) 1 (inv ok) /\
 drives hold 1 (la (op same) (node 177696)) /\
 drives (p 177701 161 806) 1 (inv same) /\
 drives snap 1 (la (op fill) (node 177701)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma drive:
 drives input_line 26 (VExprCond (op snap) (op cur) (RV.lit 26 0)) /\
 drives lff 26 (VExprCond (op hold) (op saved_line) (op input_line)) /\
 drives take 1 (VExprCond (op hold) (RV.lit 1 1) (op snap)) /\
 drives vff 1 (VExprCond (node 2) (op take) (RV.lit 1 0)) /\
 Capture.ff 1 (direct present 1) (direct vff 1) /\
 Capture.ff 26 (direct saved_line 26) (direct lff 26).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillPins.
