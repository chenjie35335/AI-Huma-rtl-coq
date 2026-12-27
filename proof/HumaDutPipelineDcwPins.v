From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineWriteReq HumaDutCapture HumaDutExMulCapture. Import ExMulCapture.
Module PipelineDcwPins.
Import NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage PipelineWriteReq.
Record port:=Port {hitok:link;io:link;cam:link;blk:link;pref:link;pair0:link;mem:link;pair1:link;free:link;pair2:link;ready:link;
 ffio:link;ffcam:link;ffblk:link;pf:link;miss:link}.
Definition pins (i:nat):=match i with
 |14%nat=>Port (L 282285 791 188) (L 282283 792 902) (L 100416 802 366) (L 114339 803 113) (L 114338 802 426) (L 114340 792 296) (L 114341 793 512) (L 114342 793 724) (L 114343 802 394) (L 114344 802 427) (L 114345 13 416) (L 245570 855 719) (L 245565 855 714) (L 245566 855 715) (L 94118 12 417) (L 94119 12 418)
 |15%nat=>Port (L 282281 791 522) (L 282279 793 117) (L 103977 802 384) (L 114353 803 277) (L 114352 803 38) (L 114354 792 501) (L 114355 793 585) (L 114356 793 734) (L 114357 802 416) (L 114358 803 39) (L 114359 13 417) (L 245581 855 730) (L 245576 855 725) (L 245577 855 726) (L 94164 12 428) (L 94165 12 429)
 |16%nat=>Port (L 282277 791 848) (L 282275 793 312) (L 107511 802 387) (L 114368 803 280) (L 114367 803 42) (L 114369 792 634) (L 114370 793 587) (L 114371 793 737) (L 114372 802 419) (L 114373 803 43) (L 114374 13 418) (L 245592 855 741) (L 245587 855 736) (L 245588 855 737) (L 94209 12 439) (L 94210 12 440)
 |_=>Port (L 282273 794 808) (L 282271 797 262) (L 114334 805 109) (L 114383 805 268) (L 114382 805 152) (L 114384 794 858) (L 114385 797 497) (L 114386 797 669) (L 114387 805 133) (L 114388 805 153) (L 114389 13 419) (L 245603 855 752) (L 245598 855 747) (L 245599 855 748) (L 94254 12 450) (L 94255 12 451)
 end.
Definition busy i:=t (L 271482 874 230) 7 (Z.of_nat i-14).
Definition wired i:=let y:=line i in let r:=line1 i in let p:=pins i in
 drives (hitok p) 1 (VExprCond (tap_expr 1 (ask r)) (op (hit r)) (RV.lit 1 1)) /\
 atwidth (io p) 1 /\ atwidth (cam p) 1 /\ proper 1 (busy i) /\ atwidth (pref p) 1 /\
 drives (blk p) 1 (la (op (pref p)) (tap_expr 1 (busy i))) /\
 drives (pair0 p) 1 (la (tap_expr 1 (v r)) (op (hitok p))) /\
 drives (mem p) 1 (VExprUniOp VUniNot (op (io p))) /\
 drives (pair1 p) 1 (la (op (pair0 p)) (op (mem p))) /\
 drives (free p) 1 (VExprUniOp VUniNot (op (cam p))) /\
 drives (pair2 p) 1 (la (op (pair1 p)) (op (free p))) /\
 drives (ready p) 1 (VExprUniOp VUniNot (tap_expr 1 (busy i))) /\
 drives (l1 (row i)) 1 (la (op (pair2 p)) (op (ready p))) /\
 Capture.ff 1 (direct (ffio p) 1) (direct (io p) 1) /\
 Capture.ff 1 (direct (ffcam p) 1) (direct (cam p) 1) /\
 Capture.ff 1 (direct (ffblk p) 1) (direct (blk p) 1) /\
 atwidth (ffio p) 1 /\ atwidth (ffcam p) 1 /\ atwidth (ffblk p) 1 /\
 atwidth (latch r) 2 /\ atwidth (act y) 1 /\
 drives (pf p) 1 (VExprBinOp VBinEq (op (latch r)) (RV.lit 2 2)) /\
 drives (miss p) 1 (VExprBinOp VBinEq (op (latch r)) (RV.lit 2 1)).
Lemma wires i:(14<=i<18)%nat -> wired i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
End PipelineDcwPins.
