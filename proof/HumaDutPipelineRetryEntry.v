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
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadBits.
From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteReq HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain HumaDutPipelineWriteFeedback.
Import PipelineWriteBits PipelineWriteReq PipelineWriteValid ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.
Module PipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback.
Record rowpin:=Row { idle:link; allowed:link; blocked:link; avail:link; reissue:link; bank:link; hazard:link; free:link; candidate:link; grant:link }.
Definition lane (i:nat):=match i with
 |14%nat=>Row (p 177568 803 632) (p 177569 122 705) (p 193203 120 140) (p 177571 804 185) (p 177703 804 418) (p 177743 804 371) (p 177744 804 422) (p 177745 804 457) (p 177746 804 497) (p 177747 817 118)
 |15%nat=>Row (p 177581 803 732) (p 177582 122 775) (p 193209 120 144) (p 177584 804 264) (p 177705 804 435) (p 177776 804 394) (p 177777 804 439) (p 177778 804 475) (p 177779 804 521) (p 177780 817 119)
 |16%nat=>Row (p 177596 803 735) (p 177597 122 845) (p 193216 120 148) (p 177599 804 269) (p 177707 804 442) (p 177813 804 408) (p 177814 804 446) (p 177815 804 483) (p 177816 805 2) (p 177818 817 120)
 |_=>Row (p 177612 810 162) (p 177613 122 915) (p 193222 120 152) (p 177615 811 330) (p 177709 812 691) (p 177851 812 384) (p 177852 812 699) (p 177853 814 193) (p 177854 815 335) (p 177855 817 391)
 end.
Definition fill:=p 185496 128 217.
Definition taken:=p 177700 287 207.
Definition resend_new:=pack7 (p 177664 156 764) (p 177648 521 252) (p 177632 521 246) (p 177617 812 374) (p 177602 804 400) (p 177586 804 388) (p 177573 804 367).
Definition grants:=pack7 (p 177973 817 124) (p 177932 817 123) (p 177893 817 122) (p 177855 817 391) (p 177818 817 120) (p 177780 817 119) (p 177747 817 118).
Definition issue st i:=flag st (id (PipelineWriteAgain.retry (PipelineWriteAgain.wires i))).
Definition pending st i:=waiting st i || issue st i.
Definition fresh st i:=flag st (id (gate (row i))).
Definition no_block st i:=flag st (id (blocked (lane i)))=false.
Definition first st i:=pending st i=true /\ forall j,(14<=j<i)%nat -> pending st j=false.
Definition shape i:=let r:=lane i in let w:=wires i in let g:=PipelineWriteAgain.wires i in
 atwidth (blocked r) 1 /\
 drives (idle r) 1 (VExprUniOp VUniNot (op (gate (row i)))) /\
 drives (allowed r) 1 (VExprUniOp VUniNot (op (blocked r))) /\
 drives (PipelineWriteAgain.good g) 1 (la (op (idle r)) (op (allowed r))) /\
 drives (avail r) 1 (VExprUniOp VUniNot (op (parked (row i)))) /\
 drives (branch w) 1 (la (op (PipelineWriteAgain.good g)) (op (avail r))) /\
 drives (reissue r) 1 (VExprBinOp VBinLOr (op (parked (row i))) (op (useNew w))) /\
 drives (key i) 1 (VExprUniOp VUniNot (op (reissue r))) /\
 atwidth (bank r) 1 /\ drives (hazard r) 1 (la (op taken) (op (bank r))) /\
 drives (free r) 1 (VExprUniOp VUniNot (op (hazard r))) /\
 drives (candidate r) 1 (la (op (request w)) (op (free r))) /\
 drives (grant r) 1 (la (op (candidate r)) (op (sel (at_ i 5)))) /\
 ArbBus.field grants (Z.of_nat i-14) 1=Some (Some (direct (grant r) 1)) /\
 ArbBus.field resend_new (Z.of_nat i-14) 1=Some (Some (direct (useNew w) 1)).
Lemma verified i:(14<=i<18)%nat -> shape i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Lemma wiring:
 atwidth fill 1 /\ atwidth (p 177699 286 137) 1 /\ drives taken 1 (la (op fill) (node 177699)) /\
 ArbBus.valid grants /\ ArbBus.valid resend_new /\
 drives (p 178570 817 476) 7 (ExLoadBits.invert (RV.resize 7 (ArbBus.expr grants))) /\
 drives (p 177999 812 692) 7 (ExLoadBits.invert (RV.resize 7 (ArbBus.expr resend_new))) /\
 drives (p 178571 817 560) 7 (VExprBinOp VBinBAnd (ArbBus.expr order) (node 178570)) /\
 drives (p 327402 817 646) 7 (keep 7 (node 178571)) /\
 Capture.ff 7 (direct retryV 7) (direct (p 327402 817 646) 7).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineRetryEntry.
