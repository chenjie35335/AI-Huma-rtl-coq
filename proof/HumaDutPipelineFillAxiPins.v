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

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

From Huma Require Import HumaDutPipelineFillQueue.
Import PipelineFillQueue.

Module PipelineFillAxiPins.
Definition llc:=p 268644 871 1381.
Definition queue:=p 268491 871 1228.
Definition qff:=p 324220 120 205.
Definition rff:=p 324221 111 526.
Definition enq:=p 194948 102 629.
Definition age:=p 194953 102 631.
Definition newq:=p 324222 117 458.
Definition kept:=p 324224 107 67.
Definition bump:=p 194958 111 525.
Definition newr:=p 324225 107 68.
Definition cleared:=p 324226 67 99.
Definition room:=p 194946 16 390.
Definition free:=p 194945 16 150.
Definition ready:=p 194947 67 274.
Definition live:=p 194951 16 391.
Definition ok:=p 194952 67 275.
Definition zero:=p 194949 0 479.
Definition stop:=p 194950 16 393.
Definition accepted:=p 194954 16 151.
Definition prev:=p 194956 16 392.
Lemma response_path:
 atwidth queue 2 /\ atwidth resp 1 /\
 drives zero 1 (VExprUniOp VUniNot (RV.lit 1 1)) /\ drives stop 1 (la (op resp) (op zero)) /\
 drives ok 1 (inv stop) /\ drives live 1 (VExprUniOp VUniOr (op queue)) /\
 drives age 1 (la (op live) (op ok)) /\
 atwidth cleared 1 /\ drives newr 1 (VExprCond (op age) (RV.lit 1 1) (op cleared)) /\
 drives rff 1 (VExprCond (node 2) (op newr) (RV.lit 1 0)) /\
 Capture.ff 1 (direct resp 1) (direct rff 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma queue_path:
 atwidth llc 1 /\ drives free 1 (inv resp) /\
 drives room 1 (VExprBinOp VBinLt (op queue) (RV.lit 2 2)) /\
 drives ready 1 (la (op free) (op room)) /\ drives enq 1 (la (op llc) (op ready)) /\
 atwidth prev 2 /\ drives kept 2 (VExprCond (op age) (op prev) (op queue)) /\
 drives bump 2 (VExprBinOp VBinAdd (op kept) (RV.lit 2 1)) /\
 drives newq 2 (VExprCond (op enq) (op bump) (op kept)) /\
 drives qff 2 (VExprCond (node 2) (op newq) (RV.lit 2 0)) /\
 Capture.ff 2 (direct queue 2) (direct qff 2).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillAxiPins.
