From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutPack.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutArb.
Import Arb.

From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutArbGate.

Module PipelineWakeDivPick.
Import ExMulMask.
Definition mask e:=let two:=double 1 e in let four:=double 2 two in join 43 32 (join 11 8 (join 3 2 e two) (double 4 four)) (fill e).
Definition t0:=Cat (sub 16463 418 14 165 158 7) (Cat (sub 16463 418 14 165 38 32) (Lit 4 15)).
Definition t2:=Cat (sub 16780 454 354 165 158 7) (Cat (sub 16780 454 354 165 38 32) (Lit 4 15)).
Definition arm0 (b:bool):=if b then L 7355 511 485 else L 7333 511 484.
Definition arm2 (b:bool):=if b then L 7356 524 524 else L 7334 524 522.
Definition mux (b:bool):=if b then L 7357 526 252 else L 7335 526 250.
Definition any_ (b:bool):=if b then L 7366 524 525 else L 7343 524 523.
Definition x b:=gate 7325 (Z.b2z b).
Definition y b:=gate 7331 (Z.b2z b).
Lemma pins b:stage 43 mask (arm0 b) t0 (x b) /\ stage 43 mask (arm2 b) t2 (y b) /\
 drives (mux b) 43 (VExprBinOp VBinBOr (op (arm0 b)) (op (arm2 b))) /\
 atwidth (mux b) 43 /\ drives (any_ b) 1 (VExprUniOp VUniOr (join 2 1 (y b) (x b))).
Proof. destruct b;vm_compute;repeat split;auto;try discriminate. Qed.
Lemma expand43 d st:expand d st 43 mask.
Proof.
 intros e b T. pose proof (ArbGate.expand d st e b T) as V.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as Q.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) Q Q) as R.
 pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) T Q) as U.
 pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) R R) as A0.
 pose proof (join_value d st 3 8 _ _ _ _ ltac:(lia) ltac:(lia) U A0) as W.
 pose proof (join_value d st 11 32 _ _ _ _ ltac:(lia) ltac:(lia) W V) as A.
 destruct b;exact A.
Qed.
End PipelineWakeDivPick.
