From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScGrow HumaDutNpcDeepLdRotate HumaDutExLoadMaskCore.
From Huma Require Import HumaDutNpcDeepLdCuts.
From Huma Require Import HumaDutNpcDeepLdMask HumaDutNpcDeepLdIqRpBits HumaDutReadRoute
 HumaDutGuard HumaDutExDiv HumaDutNpcDeepStaTlbGo.
Module PipelineStoreDrainPins.
Import ReadZero.
Record lane:=Port { sink:link; middle:link; bundle:link; unused:link; two:link; second:link;
 first:link; mask1:link; mask0:link; x0:link; x1:link; issue:link; grant:link; enable:link; cand:link;
 free:link; other:link; ready:link; d0:link; allow:link; inv:link; d1:link; prev:link }.
Definition lanes:=[Port (L 333212 502 793) (L 333208 502 202) (L 333207 96 83) (L 382705 8 2109) (L 245519 855 668) (L 232047 57 170) (L 156091 13 1091) (L 156092 13 1093) (L 156091 13 1091) (L 245515 855 664) (L 245516 855 665) (L 156053 501 521) (L 155744 465 0) (L 156052 501 94) (L 155742 461 187) (L 155743 288 265) (L 155741 57 227) (L 155637 457 939) (L 155633 454 328) (L 155636 456 28) (L 155634 13 1092) (L 155635 454 329) (L 0 0 0);
Port (L 333202 509 92) (L 333198 507 102) (L 333197 504 835) (L 382702 8 2106) (L 245532 855 681) (L 232049 504 438) (L 232048 503 690) (L 156101 13 1098) (L 156100 13 1095) (L 245528 855 677) (L 245529 855 678) (L 156065 501 522) (L 155836 465 1) (L 156064 501 95) (L 155834 461 188) (L 155835 295 270) (L 155833 57 233) (L 155643 457 940) (L 155638 454 330) (L 155642 456 29) (L 155639 13 1096) (L 155641 454 331) (L 333212 502 793);
Port (L 333192 521 261) (L 333188 519 136) (L 333187 517 314) (L 382698 8 2102) (L 245545 855 694) (L 232051 513 206) (L 232050 511 133) (L 156112 13 1104) (L 156110 13 1100) (L 245541 855 690) (L 245542 855 691) (L 156078 501 523) (L 155929 465 2) (L 156077 501 96) (L 155927 461 189) (L 155928 295 269) (L 155926 57 234) (L 155648 457 941) (L 155644 454 332) (L 155647 456 30) (L 155645 13 1101) (L 155646 454 333) (L 333202 509 92);
Port (L 333181 531 605) (L 333177 527 174) (L 333176 525 263) (L 382693 8 2097) (L 245558 855 707) (L 232053 524 346) (L 232052 523 183) (L 156121 13 1111) (L 156120 13 1106) (L 245554 855 703) (L 245555 855 704) (L 156089 501 524) (L 156041 465 3) (L 156088 501 97) (L 156039 461 190) (L 156040 295 268) (L 156038 57 235) (L 155654 457 942) (L 155650 454 334) (L 155653 456 31) (L 155651 13 1107) (L 155652 454 335) (L 333192 521 261)].
Definition at_lane i:=nth i lanes (hd (Port (L 333212 502 793) (L 333208 502 202) (L 333207 96 83) (L 382705 8 2109) (L 245519 855 668) (L 232047 57 170) (L 156091 13 1091) (L 156092 13 1093) (L 156091 13 1091) (L 245515 855 664) (L 245516 855 665) (L 156053 501 521) (L 155744 465 0) (L 156052 501 94) (L 155742 461 187) (L 155743 288 265) (L 155741 57 227) (L 155637 457 939) (L 155633 454 328) (L 155636 456 28) (L 155634 13 1092) (L 155635 454 329) (L 0 0 0)) lanes).
Definition both p a b:=drives p 1 (VExprBinOp VBinLAnd (op a) (op b)).
Definition control l:=
 atwidth (d0 l) 1 /\ atwidth (d1 l) 1 /\ atwidth (two l) 1 /\ atwidth (enable l) 1 /\
 atwidth (other l) 1 /\ atwidth (free l) 1 /\
 both (issue l) (grant l) (enable l) /\ both (grant l) (cand l) (free l) /\
 both (cand l) (other l) (ready l) /\ both (ready l) (d0 l) (allow l) /\
 drives (allow l) 1 (VExprBinOp VBinLOr (op (inv l)) (op (d1 l))) /\
 drives (inv l) 1 (VExprUniOp VUniNot (op (two l))).
Definition high l:=if id (prev l)=?0 then RV.lit 64 0 else op (prev l).
Definition connection l:=
 atwidth (x0 l) 6 /\ atwidth (x1 l) 6 /\
 drives (mask0 l) 64 (NpcDeepLdMask.shift (x0 l)) /\ drives (mask1 l) 64 (NpcDeepLdMask.shift (x1 l)) /\
 (if id (prev l)=?0 then first l=mask0 l else atwidth (prev l) 64 /\
 drives (first l) 64 (ExLoadBits.either (op (prev l)) (op (mask0 l)))) /\
 drives (second l) 64 (ExLoadBits.either (op (first l)) (op (mask1 l))) /\
 drives (bundle l) 64 (VExprCond (op (two l)) (op (second l)) (op (first l))) /\
 input_at (id (unused l)) (page (unused l)) (idx (unused l)) /\
 drives (middle l) 64 (VExprCond (op (issue l)) (op (bundle l)) (op (unused l))) /\
 drives (sink l) 64 (VExprCond (op (issue l)) (op (middle l)) (high l)).
Lemma cert i:(i<4)%nat -> control (at_lane i) /\ connection (at_lane i).
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End PipelineStoreDrainPins.
