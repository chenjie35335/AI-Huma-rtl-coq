From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutExMulCapture HumaDutCapture.

From Huma Require Import HumaDutPipelineWakeDivPick HumaDutNpcDeepLdIqTagBits.
Module PipelineWakeDivPins.
Import ExMulCapture PipelineWakeDivPick.
Definition count (b:bool):=if b then L 244923 855 72 else L 244919 855 68.
Definition mask_ (b:bool):=if b then L 244924 855 73 else L 244920 855 69.
Definition dst (b:bool):=if b then L 244925 855 74 else L 244921 855 70.
Definition live (b:bool):=if b then L 244926 855 75 else L 244922 855 71.
Definition nonzero (b:bool):=if b then L 7358 3 671 else L 7336 3 668.
Definition counting (b:bool):=if b then L 7359 21 79 else L 7337 21 77.
Definition ok (b:bool):=if b then L 7362 526 253 else L 7339 526 251.
Definition decr (b:bool):=if b then L 7363 3 672 else L 7340 3 669.
Definition nc (b:bool):=if b then L 7364 528 115 else L 7341 528 111.
Definition nd (b:bool):=if b then L 7365 528 116 else L 7342 528 112.
Definition nm (b:bool):=if b then L 7367 528 117 else L 7344 528 113.
Definition over (b:bool):=if b then L 7368 532 924 else L 7345 532 920.
Definition conflict (b:bool):=if b then L 7369 535 461 else L 7346 535 459.
Definition kill (b:bool):=if b then L 7370 538 277 else L 7347 538 276.
Definition keep0 (b:bool):=if b then L 7371 528 118 else L 7349 528 114.
Definition keep1 (b:bool):=if b then L 7372 539 848 else L 7350 539 847.
Definition next (b:bool):=if b then L 7373 541 194 else L 7351 541 193.
Definition marked (b:bool):=if b then L 7374 532 925 else L 7352 532 921.
Definition zero_ (b:bool):=if b then L 7375 3 673 else L 7353 3 670.
Definition fire (b:bool):=if b then L 7376 21 80 else L 7354 21 78.
Definition ff_mask (b:bool):=if b then L 273435 535 462 else L 273468 535 460.
Definition ff_dst (b:bool):=if b then L 273436 532 923 else L 273469 532 919.
Definition ff_count (b:bool):=if b then L 273437 532 922 else L 273470 532 918.
Definition ff_live (b:bool):=if b then L 273438 551 250 else L 273471 551 249.
Definition latch w l src ff:=drives ff w (ReadZero.keep w (op src)) /\ Capture.ff w (direct l w) (direct ff w).
Definition select b l w i src:=drives l w (VExprCond (op (any_ b)) (tap_expr w (ReadZero.t (mux b) 43 i)) (op src)).
Lemma fields b :
 atwidth (any_ b) 1 /\ atwidth (mux b) 43 /\
 atwidth (count b) 4 /\ atwidth (mask_ b) 32 /\ atwidth (dst b) 7 /\ atwidth (live b) 1 /\
 latch 4 (count b) (nc b) (ff_count b) /\ latch 7 (dst b) (nd b) (ff_dst b) /\
 latch 32 (mask_ b) (marked b) (ff_mask b) /\ latch 1 (live b) (next b) (ff_live b) /\
 select b (nc b) 4 0 (decr b) /\ select b (nd b) 7 36 (dst b) /\ select b (nm b) 32 4 (mask_ b) /\
 drives (decr b) 4 (VExprBinOp VBinSub (op (count b)) (RV.lit 4 1)) /\
 drives (marked b) 32 (NpcDeepLdIqTagBits.gate (direct (nm b) 32)).
Proof. destruct b;vm_compute;repeat split;auto;try discriminate. Qed.
Lemma control b :
 drives (nonzero b) 1 (VExprUniOp VUniOr (op (count b))) /\
 drives (counting b) 1 (la (op (live b)) (op (nonzero b))) /\
 drives (ok b) 1 (VExprBinOp VBinLOr (op (any_ b)) (op (counting b))) /\
 drives (keep0 b) 1 (la (op (ok b)) (node 53168)) /\
 drives (over b) 32 (VExprBinOp VBinBAnd (op (nm b)) (node 165934)) /\
 drives (conflict b) 1 (VExprUniOp VUniOr (op (over b))) /\
 drives (kill b) 1 (la (node 7241) (op (conflict b))) /\
 drives (keep1 b) 1 (VExprUniOp VUniNot (op (kill b))) /\
 drives (next b) 1 (la (op (keep0 b)) (op (keep1 b))) /\
 drives (zero_ b) 1 (VExprUniOp VUniNot (op (count b))) /\
 drives (fire b) 1 (la (op (live b)) (op (zero_ b))).
Proof. destruct b;vm_compute;repeat split;auto;try discriminate. Qed.
End PipelineWakeDivPins.
