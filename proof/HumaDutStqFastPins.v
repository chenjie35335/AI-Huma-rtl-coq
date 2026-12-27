From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
Module StqFastPins.
Record taps := Taps { isword : pin; sb : pin; sh : pin; db : pin; dh : pin;
  sx : pin; dx : pin; strobe : pin; shifted : pin;
  m8 : pin; m16 : pin; m32 : pin; mW : pin; mH : pin; masked : pin }.
Definition shift w x y := VExprBinOp VBinShl x
  (VExprCond (VExprBinOp VBinLt y (RV.lit 32 w)) y (RV.lit 32 w)).
Definition sel3 t p bad b h w zero :=
 let m:=join 3 2 (Stq.ref (byte t)) (join 2 1 (Stq.ref (half t)) (Stq.ref (isword p))) in
 let pickbit i:=VExprPriSelectConstRange m (RV.num i) (RV.num i) in
 VExprCond (VExprBinOp VBinBAnd m (VExprBinOp VBinSub m (RV.lit 3 1))) (Stq.ref bad)
  (VExprCond (pickbit 2) b (VExprCond (pickbit 1) h (VExprCond (pickbit 0) w zero))).
Definition cmp t w := VExprBinOp VBinEq (join 6 3 (low (id (bytes t)) 3) (RV.lit 3 0)) (RV.lit 6 w).
Definition iso p := input_at (id p) (pg p) (ix p).
Definition verified t p :=
 let off:=sl (entry t) 87 2 in let amt:=join 5 3 off (RV.lit 3 0) in
 let narrow w:=join 32 w (RV.lit (32-w) 0) (sl (entry t) 55 w) in
 Stq.drives (isword p) 1 (VExprBinOp VBinEq (sl (entry t) 52 2) (RV.lit 2 2)) /\
 Stq.drives (sb p) 5 (shift 5 (RV.lit 5 1) off) /\
 Stq.drives (sh p) 5 (shift 5 (RV.lit 5 3) off) /\
 Stq.drives (db p) 32 (shift 32 (narrow 8) amt) /\
 Stq.drives (dh p) 32 (shift 32 (narrow 16) amt) /\
 iso (sx p) /\ iso (dx p) /\
 Stq.drives (strobe p) 5 (sel3 t p (sx p) (Stq.ref (sb p)) (Stq.ref (sh p)) (RV.lit 5 15) (RV.lit 5 0)) /\
 Stq.drives (shifted p) 32 (sel3 t p (dx p) (Stq.ref (db p)) (Stq.ref (dh p)) (sl (entry t) 55 32) (RV.lit 32 0)) /\
 Stq.drives (m8 p) 1 (cmp t 8) /\ Stq.drives (m16 p) 1 (cmp t 16) /\ Stq.drives (m32 p) 1 (cmp t 32) /\
 Stq.drives (mW p) 32 (VExprCond (Stq.ref (m32 p)) (RV.lit 32 (2^32-1)) (RV.lit 32 0)) /\
 Stq.drives (mH p) 32 (VExprCond (Stq.ref (m16 p)) (RV.lit 32 65535) (Stq.ref (mW p))) /\
 Stq.drives (masked p) 32 (VExprCond (Stq.ref (m8 p)) (RV.lit 32 255) (Stq.ref (mH p))).
Definition pins0 := Taps
  (Stq.Pin 344711 251 104) (Stq.Pin 174767 251 100) (Stq.Pin 174768 251 101)
  (Stq.Pin 174770 251 102) (Stq.Pin 174771 251 103) (Stq.Pin 388214 11 964)
  (Stq.Pin 388073 11 823) (Stq.Pin 344710 266 58) (Stq.Pin 344496 266 57)
  (Stq.Pin 174760 267 636) (Stq.Pin 174761 267 637) (Stq.Pin 174762 267 638)
  (Stq.Pin 174763 268 68) (Stq.Pin 174765 268 466) (Stq.Pin 174766 269 588).
Definition pins1 := Taps
  (Stq.Pin 344066 251 133) (Stq.Pin 174810 251 129) (Stq.Pin 174811 251 130)
  (Stq.Pin 174813 251 131) (Stq.Pin 174814 251 132) (Stq.Pin 387872 11 622)
  (Stq.Pin 387832 11 582) (Stq.Pin 344065 266 71) (Stq.Pin 343877 266 70)
  (Stq.Pin 174803 267 644) (Stq.Pin 174804 267 645) (Stq.Pin 174805 267 646)
  (Stq.Pin 174807 268 75) (Stq.Pin 174808 268 470) (Stq.Pin 174809 269 592).
Definition pins2 := Taps
  (Stq.Pin 343465 251 162) (Stq.Pin 174849 251 158) (Stq.Pin 174850 251 159)
  (Stq.Pin 174853 251 160) (Stq.Pin 174854 251 161) (Stq.Pin 387640 11 390)
  (Stq.Pin 387475 11 225) (Stq.Pin 343464 266 84) (Stq.Pin 343225 266 83)
  (Stq.Pin 174842 267 652) (Stq.Pin 174843 267 653) (Stq.Pin 174845 267 654)
  (Stq.Pin 174846 268 82) (Stq.Pin 174847 268 474) (Stq.Pin 174848 269 596).
Definition pins3 := Taps
  (Stq.Pin 342789 251 191) (Stq.Pin 174891 251 187) (Stq.Pin 174892 251 188)
  (Stq.Pin 174894 251 189) (Stq.Pin 174895 251 190) (Stq.Pin 387266 11 16)
  (Stq.Pin 387217 10 2131) (Stq.Pin 342788 266 97) (Stq.Pin 342597 266 96)
  (Stq.Pin 174884 267 660) (Stq.Pin 174886 267 661) (Stq.Pin 174887 267 662)
  (Stq.Pin 174888 268 89) (Stq.Pin 174889 268 478) (Stq.Pin 174890 269 600).
Definition pins4 := Taps
  (Stq.Pin 342158 251 220) (Stq.Pin 174930 251 216) (Stq.Pin 174931 251 217)
  (Stq.Pin 174932 251 218) (Stq.Pin 174933 251 219) (Stq.Pin 387023 10 1937)
  (Stq.Pin 386868 10 1782) (Stq.Pin 342157 266 110) (Stq.Pin 341911 266 109)
  (Stq.Pin 174924 267 668) (Stq.Pin 174925 267 669) (Stq.Pin 174926 267 670)
  (Stq.Pin 174927 268 96) (Stq.Pin 174928 268 482) (Stq.Pin 174929 269 604).
Definition pins5 := Taps
  (Stq.Pin 341464 251 249) (Stq.Pin 174966 251 245) (Stq.Pin 174967 251 246)
  (Stq.Pin 174968 251 247) (Stq.Pin 174969 251 248) (Stq.Pin 386683 10 1597)
  (Stq.Pin 386646 10 1560) (Stq.Pin 341463 266 123) (Stq.Pin 341271 266 122)
  (Stq.Pin 174960 267 676) (Stq.Pin 174961 267 677) (Stq.Pin 174962 267 678)
  (Stq.Pin 174963 268 103) (Stq.Pin 174964 268 486) (Stq.Pin 174965 269 608).
Definition pins6 := Taps
  (Stq.Pin 338985 251 278) (Stq.Pin 175006 251 274) (Stq.Pin 175007 251 275)
  (Stq.Pin 175008 251 276) (Stq.Pin 175009 251 277) (Stq.Pin 385326 10 240)
  (Stq.Pin 383777 9 913) (Stq.Pin 338978 266 136) (Stq.Pin 335734 266 135)
  (Stq.Pin 175000 267 684) (Stq.Pin 175001 267 685) (Stq.Pin 175002 267 686)
  (Stq.Pin 175003 268 110) (Stq.Pin 175004 268 490) (Stq.Pin 175005 269 612).
Definition pins7 := Taps
  (Stq.Pin 331274 251 307) (Stq.Pin 175045 251 303) (Stq.Pin 175046 251 304)
  (Stq.Pin 175047 251 305) (Stq.Pin 175048 251 306) (Stq.Pin 381976 8 1380)
  (Stq.Pin 381311 8 715) (Stq.Pin 331268 266 149) (Stq.Pin 329144 266 148)
  (Stq.Pin 175039 267 692) (Stq.Pin 175040 267 693) (Stq.Pin 175041 267 694)
  (Stq.Pin 175042 268 117) (Stq.Pin 175043 268 494) (Stq.Pin 175044 269 617).
Definition pins i := nth i [pins0;pins1;pins2;pins3;pins4;pins5;pins6;pins7] pins0.
Lemma checked i : (i<8)%nat -> verified (StqLanes.get i) (pins i).
Proof.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];intro N;try lia;
   vm_compute;repeat constructor;discriminate.
Qed.
End StqFastPins.
