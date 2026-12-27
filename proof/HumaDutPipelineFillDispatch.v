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

From Huma Require Import HumaDutExMulCapture HumaDutExLoadBits.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

From Huma Require Import HumaDutPipelineFillUp.
Import PipelineFillUp.

Import ArbBus.
Module PipelineFillDispatch.
Definition bus:=(Cat (Cat (Cat (Wire 1 (direct (p 268537 871 1274) 1)) (Wire 32 (direct (p 268531 871 1268) 32))) (Cat (Cat (Wire 8 (direct (p 268535 871 1272) 8)) (Wire 4 (direct (p 268534 871 1271) 4))) (Cat (Wire 1 (direct (p 268532 871 1269) 1)) (Wire 512 (direct (p 268533 871 1270) 512))))) (Cat (Cat (Cat (Wire 64 (direct (p 268536 871 1273) 64)) (Wire 1 (direct (p 268544 871 1281) 1))) (Cat (Wire 32 (direct (p 268538 871 1275) 32)) (Wire 8 (direct (p 268542 871 1279) 8)))) (Cat (Cat (Wire 4 (direct (p 268541 871 1278) 4)) (Wire 1 (direct (p 268539 871 1276) 1))) (Cat (Wire 512 (direct (p 268540 871 1277) 512)) (Wire 64 (direct (p 268543 871 1280) 64)))))).
Definition preempt:=p 194556 466 663.
Definition removed:=p 194577 470 673.
Definition mask:=p 232030 472 869.
Definition cut:=p 232031 474 876.
Definition pre:=p 277040 477 107.
Definition dispatch:=p 194603 485 188.
Definition chosen:=p 194599 487 88.
Definition high:=p 276940 501 100.
Definition low:=p 276934 501 99.
Definition kept:=p 276939 492 362.
Lemma pins:
 valid bus /\ atwidth preempt 1 /\ atwidth removed 1244 /\
 drives mask 1244 (ExLoadBits.invert (RV.resize 1244 (op removed))) /\
 drives cut 1244 (ExLoadBits.both (expr bus) (op mask)) /\
 drives pre 1244 (VExprCond (op preempt) (op cut) (expr bus)) /\
 atwidth dispatch 1 /\ proper 1 (t chosen 6 4) /\ proper 622 (t pre 1244 622) /\
 drives kept 622 (VExprCond (tap_expr 1 (t chosen 6 4)) (RV.lit 622 0) (tap_expr 622 (t pre 1244 622))) /\
 drives high 622 (VExprCond (op dispatch) (op kept) (node 366502)) /\
 input_at 366502 1 1898 /\ atwidth low 622 /\
 drives dis 1244 (VExprCond (op dispatch) (join 1244 622 (op high) (op low)) (op pre)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillDispatch.
