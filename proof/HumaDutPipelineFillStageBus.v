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

From Huma Require Import HumaDutPipelineFillDispatch.
Import PipelineFillDispatch.

Module PipelineFillStageBus.
Definition stg:=p 276785 519 143.
Definition value_d:=p 276970 517 321.
Definition prebus:=p 277042 470 676.
Definition post:=p 276936 513 213.
Definition chosen5:=p 276935 511 140.
Definition mid:=p 276942 509 101.
Definition chosen4:=p 276941 507 113.
Definition lower:=p 276948 504 847.
Definition v:=p 268510 871 1247.
Definition wr:=p 268506 871 1243.
Definition master:=p 268507 871 1244.
Definition tag i:=tap_expr 1 (t chosen 6 i).
Definition send i v:=join 625 621 (RV.lit 4 v) (tap_expr 621 (t pre 1244 i)).
Lemma layout:
 Capture.ff 1 (direct v 1) (t stg 625 624) /\ Capture.ff 1 (direct wr 1) (t stg 625 623) /\
 Capture.ff 2 (direct master 2) (t stg 625 621) /\
 drives stg 625 (VExprCond (node 2) (op value_d) (RV.lit 625 0)) /\
 drives value_d 625 (VExprCond (op dispatch) (op post) (op prebus)) /\
 atwidth prebus 625 /\
 drives post 625 (VExprCond (op dispatch) (op chosen5) (node 366500)) /\ input_at 366500 1 1896 /\
 drives chosen5 625 (VExprCond (tag 5) (send 0 13) (op mid)) /\
 drives mid 625 (VExprCond (op dispatch) (op chosen4) (node 366503)) /\ input_at 366503 1 1899 /\
 drives chosen4 625 (VExprCond (tag 4) (send 622 12) (op lower)) /\ atwidth lower 625 /\
 proper 1 (t chosen 6 4) /\ proper 1 (t chosen 6 5) /\ proper 621 (t pre 1244 0) /\ proper 621 (t pre 1244 622).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillStageBus.
