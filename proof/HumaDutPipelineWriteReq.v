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

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache HumaDutNpcDeepLdIqLsuStage
 HumaDutNpcDeepLdIqLsuValid.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid PipelineWriteCache.
Module PipelineWriteReq.
Record lane:=R {data:link; next:link; gate:link; back:link; parked:link; extra:link; send:link; l1:link}.
Definition row (i:nat):=match i with
 |14%nat=>R (L 327357 818 733) (L 177579 806 830) (L 177512 803 523) (L 177578 804 188)
  (L 177567 804 96) (L 114398 806 721) (L 114347 803 351) (L 114346 803 114)
 |15%nat=>R (L 327353 818 731) (L 177594 806 831) (L 177513 803 623) (L 177593 804 267)
  (L 177580 804 176) (L 114403 806 722) (L 114362 803 450) (L 114360 803 278)
 |16%nat=>R (L 327348 818 729) (L 177609 806 832) (L 177514 803 626) (L 177607 804 272)
  (L 177595 804 178) (L 114409 806 723) (L 114377 803 452) (L 114375 803 281)
 |_=>R (L 327344 818 727) (L 177624 811 423) (L 177515 810 68) (L 177623 811 333)
  (L 177610 811 241) (L 114414 806 724) (L 114392 805 383) (L 114390 805 269)
 end.
Definition saved (i:nat):=L (271463+(Z.of_nat i-14)) 874 (211+(i-14))%nat.
Definition pf i:=slice1 (L 177994 818 430) i.
Definition pla i:=ArbBus.Cat (ArbBus.Zero 22)
 (ArbBus.Cat (ArbBus.Wire 4 (direct (extra (row i)) 4)) (ArbBus.Wire 6 (entry (line1 i)))).
Definition prod i:=if Nat.eqb i 17 then op (L 177403 809 565) else op (send (row i)).
Definition source i:=if Nat.eqb i 17 then op (L 177405 809 566) else ArbBus.expr (pla i).
Definition path i:=let r:=row i in
 Capture.ff 32 (direct (slot i) 32) (direct (data r) 32) /\
 drives (data r) 32 (VExprCond (tap_expr 1 (pf i)) (RV.lit 32 2147483648) (op (next r))) /\
 proper 1 (pf i) /\ drives (next r) 32 (VExprCond (op (gate r)) (source i) (op (back r))) /\
 drives (back r) 32 (VExprCond (op (parked r)) (op (saved i)) (op (slot i))) /\
 atwidth (parked r) 1 /\ atwidth (saved i) 32 /\ atwidth (slot i) 32 /\
 drives (gate r) 1 (VExprBinOp VBinBAnd (prod i) (RV.lit 1 1)) /\
 drives (send r) 1 (la (op (enabled (line i))) (op (l1 r))) /\ atwidth (enabled (line i)) 1 /\
 atwidth (l1 r) 1 /\ ArbBus.valid (pla i).
Lemma checked i:(14<=i<18)%nat -> path i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
End PipelineWriteReq.
