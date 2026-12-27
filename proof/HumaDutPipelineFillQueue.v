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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

Module PipelineFillQueue.
Definition depth:=p 271523 874 271.
Definition resp:=p 268492 871 1229.
Definition any:=p 191931 16 149.
Definition pop:=p 191932 67 98.
Definition remain:=p 191936 102 483.
Definition add:=p 192239 278 767.
Definition guard:=p 192238 106 499.
Definition push:=p 185247 277 204.
Definition size:=p 192242 279 634.
Definition qff:=p 281114 286 269.
Definition extend k:=join 4 1 (RV.lit 3 0) (op k).
Lemma layout:
 atwidth depth 4 /\ atwidth resp 1 /\
 drives any 1 (VExprUniOp VUniOr (op depth)) /\
 drives pop 1 (la (op resp) (op any)) /\
 drives remain 4 (VExprBinOp VBinSub (op depth) (extend pop)) /\
 drives available 4 (VExprBinOp VBinSub (RV.lit 4 8) (op remain)) /\
 drives guard 1 (VExprBinOp VBinLt (op remain) (RV.lit 4 8)) /\
 atwidth push 1 /\ drives add 1 (la (op push) (op guard)) /\
 drives size 4 (VExprBinOp VBinAdd (op remain) (extend add)) /\
 drives qff 4 (VExprCond (node 2) (op size) (RV.lit 4 0)) /\
 Capture.ff 4 (direct depth 4) (direct qff 4).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition cnt st:=word st 271523.
Definition response st:=flag st 268492.
Definition left st:=cnt st - Z.b2z (response st && negb (cnt st=?0)).
End PipelineFillQueue.
