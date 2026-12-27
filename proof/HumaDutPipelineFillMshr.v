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
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

Import ArbBus ExLoadBits.
Module PipelineFillMshr.
Definition inputid:=p 268484 871 1221.
Definition table:=p 271406 874 154.
Definition nofill:=p 271404 874 152.
Definition held_v:=p 271377 874 125.
Definition held_id:=p 271376 874 124.
Definition req:=p 185497 128 218.
Definition take_h:=p 185488 123 456.
Definition ready:=p 185484 67 97.
Definition held_n:=p 185483 16 24.
Definition sel:=p 185490 67 96.
Definition checked:=p 185491 111 483.
Definition ticket:=p 185486 117 419.
Definition invnf:=p 185485 16 26.
Definition ticketed:=p 185487 120 183.
Definition discard:=p 185492 117 420.
Definition drop_nf:=p 185482 123 457.
Definition cutmask:=p 185493 128 220.
Definition mask_nf:=p 185494 130 312.
Definition after_nf:=p 185495 132 567.
Definition after_done:=p 185794 300 282.
Definition resetmask:=p 185793 296 626.
Definition finished:=p 185775 288 305.
Definition alloc:=p 186007 461 176.
Definition group (a:Z->link):bus:=
 Cat (Cat (Cat (Wire 1 (direct (a 7) 1)) (Wire 1 (direct (a 6) 1))) (Cat (Wire 1 (direct (a 5) 1)) (Wire 1 (direct (a 4) 1))))
     (Cat (Cat (Wire 1 (direct (a 3) 1)) (Wire 1 (direct (a 2) 1))) (Cat (Wire 1 (direct (a 1) 1)) (Wire 1 (direct (a 0) 1)))).
Definition choose i:=p (nth (Z.to_nat i) [185441;185447;185452;185457;185462;185468;185473;185479] 0) 16 (16+i).
Definition issued i:=p (nth (Z.to_nat i) [185440;185446;185451;185456;185461;185467;185472;185478] 0) 106 (482+i).
Definition released i:=p (nth (Z.to_nat i) [185777;185779;185781;185783;185786;185788;185790;185792] 0) 295 (310+i).
Definition hit i:=p (nth (Z.to_nat i) [185776;185778;185780;185782;185784;185787;185789;185791] 0) 16 (140+i).
Definition survivor i:=p (nth (Z.to_nat i) [191843;191851;191859;191866;191874;191882;191890;191897] 0) 464 (1044+2*i).
Definition widened:=join 8 4 (RV.lit 4 0) (op inputid).
Lemma path i:0<=i<8 ->
 drives (choose i) 1 (if i=?0 then VExprUniOp VUniNot widened else VExprBinOp VBinEq widened (RV.lit 8 i)) /\
 drives (released i) 1 (la (op finished) (op (hit i))) /\ atwidth (hit i) 1 /\
 drives (survivor i) 1 (VExprBinOp VBinLOr (tap_expr 1 (t after_done 8 i)) (tap_expr 1 (t alloc 8 i))) /\
 proper 1 (t after_done 8 i) /\ proper 1 (t alloc 8 i).
Proof. intro I. assert (K:i=Z.of_nat (Z.to_nat i)) by lia.
 rewrite K. remember (Z.to_nat i) as l. do 8 (destruct l;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma routes:atwidth inputid 4 /\ atwidth table 8 /\ atwidth nofill 8 /\
 atwidth held_v 1 /\ atwidth held_id 3 /\ atwidth (p 268485 871 1222) 1 /\
 drives held_n 1 (inv held_v) /\ drives ready 1 (la (op held_n) (node 268485)) /\
 drives ticketed 1 (VExprUniOp VUniOr (op ticket)) /\ drives take_h 1 (la (op ready) (op ticketed)) /\
 drives req 3 (VExprCond (op take_h) (tap_expr 3 (t inputid 4 0)) (op held_id)) /\ proper 3 (t inputid 4 0) /\
 drives fill 1 (VExprBinOp VBinLOr (op held_v) (op take_h)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma gates: valid (group choose) /\ valid (group issued) /\ valid (group released) /\ valid (group survivor) /\
 drives sel 8 (both (expr (group choose)) (op table)) /\
 drives checked 8 (both (op sel) (expr (group issued))) /\
 drives invnf 8 (invert (RV.resize 8 (op nofill))) /\
 drives ticket 8 (both (op checked) (op invnf)) /\
 drives discard 8 (both (op checked) (op nofill)) /\
 drives cutmask 8 (VExprCond (op drop_nf) (op discard) (RV.lit 8 0)) /\ atwidth drop_nf 1 /\
 drives mask_nf 8 (invert (RV.resize 8 (op cutmask))) /\
 drives after_nf 8 (both (op table) (op mask_nf)) /\
 drives resetmask 8 (invert (RV.resize 8 (expr (group released)))) /\
 drives after_done 8 (both (op after_nf) (op resetmask)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineFillMshr.
