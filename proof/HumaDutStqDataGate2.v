From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutReadLanes HumaDutLoadCore.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDestTrace.
From Huma Require Import HumaDutStqDataGate.
Module StqDataGate2.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358281 120%nat 119%nat) (L 173911 13%nat 211%nat) (L 173912 56%nat 285%nat) (L 358280 122%nat 682%nat);
  Gate (L 357850 120%nat 118%nat) (L 173939 13%nat 212%nat) (L 173940 56%nat 286%nat) (L 357849 122%nat 681%nat);
  Gate (L 357431 120%nat 117%nat) (L 173966 13%nat 213%nat) (L 173967 56%nat 287%nat) (L 357430 122%nat 680%nat);
  Gate (L 357009 120%nat 116%nat) (L 173992 13%nat 214%nat) (L 173993 56%nat 288%nat) (L 357007 122%nat 679%nat);
  Gate (L 356582 120%nat 115%nat) (L 174019 13%nat 215%nat) (L 174020 56%nat 289%nat) (L 356581 122%nat 678%nat);
  Gate (L 356130 120%nat 114%nat) (L 174047 13%nat 216%nat) (L 174048 56%nat 290%nat) (L 356129 122%nat 677%nat);
  Gate (L 355680 120%nat 113%nat) (L 174073 13%nat 217%nat) (L 174074 56%nat 291%nat) (L 355679 122%nat 676%nat);
  Gate (L 355227 120%nat 112%nat) (L 174101 13%nat 218%nat) (L 174102 56%nat 292%nat) (L 355226 122%nat 675%nat);
  Gate (L 354777 120%nat 111%nat) (L 174126 13%nat 219%nat) (L 174127 56%nat 293%nat) (L 354776 122%nat 674%nat);
  Gate (L 354339 120%nat 110%nat) (L 174152 13%nat 220%nat) (L 174153 56%nat 294%nat) (L 354338 122%nat 673%nat);
  Gate (L 353920 120%nat 109%nat) (L 174178 13%nat 221%nat) (L 174179 56%nat 295%nat) (L 353919 122%nat 672%nat);
  Gate (L 353476 120%nat 108%nat) (L 174204 13%nat 222%nat) (L 174206 56%nat 296%nat) (L 353475 122%nat 671%nat);
  Gate (L 353070 120%nat 107%nat) (L 174231 13%nat 223%nat) (L 174232 56%nat 297%nat) (L 353069 122%nat 670%nat);
  Gate (L 352644 120%nat 106%nat) (L 174257 13%nat 224%nat) (L 174258 56%nat 298%nat) (L 352643 122%nat 669%nat);
  Gate (L 352218 120%nat 105%nat) (L 174284 13%nat 225%nat) (L 174285 56%nat 299%nat) (L 352217 122%nat 668%nat);
  Gate (L 351768 120%nat 104%nat) (L 174310 13%nat 226%nat) (L 174311 56%nat 300%nat) (L 351767 122%nat 667%nat);
  Gate (L 351320 120%nat 103%nat) (L 174336 13%nat 227%nat) (L 174337 56%nat 301%nat) (L 351319 122%nat 666%nat);
  Gate (L 350862 120%nat 102%nat) (L 174363 13%nat 228%nat) (L 174364 56%nat 302%nat) (L 350861 122%nat 665%nat);
  Gate (L 350410 120%nat 101%nat) (L 174389 13%nat 229%nat) (L 174390 56%nat 303%nat) (L 350409 122%nat 664%nat);
  Gate (L 349966 120%nat 100%nat) (L 174415 13%nat 230%nat) (L 174416 56%nat 304%nat) (L 349965 122%nat 663%nat);
  Gate (L 349523 120%nat 99%nat) (L 174441 13%nat 231%nat) (L 174442 56%nat 305%nat) (L 349522 122%nat 662%nat);
  Gate (L 349081 120%nat 98%nat) (L 174467 13%nat 232%nat) (L 174468 56%nat 306%nat) (L 349080 122%nat 661%nat);
  Gate (L 348680 120%nat 97%nat) (L 174493 13%nat 233%nat) (L 174494 56%nat 307%nat) (L 348679 122%nat 660%nat);
  Gate (L 348273 120%nat 96%nat) (L 174519 13%nat 234%nat) (L 174520 56%nat 308%nat) (L 348272 122%nat 659%nat);
  Gate (L 347855 120%nat 95%nat) (L 174545 13%nat 235%nat) (L 174546 56%nat 309%nat) (L 347854 122%nat 658%nat);
  Gate (L 347405 120%nat 94%nat) (L 174573 13%nat 236%nat) (L 174574 56%nat 310%nat) (L 347404 122%nat 657%nat);
  Gate (L 346953 120%nat 93%nat) (L 174600 13%nat 237%nat) (L 174601 56%nat 311%nat) (L 346952 122%nat 656%nat);
  Gate (L 346509 120%nat 92%nat) (L 174625 13%nat 238%nat) (L 174626 56%nat 312%nat) (L 346508 122%nat 655%nat);
  Gate (L 346050 120%nat 91%nat) (L 174653 13%nat 239%nat) (L 174654 56%nat 313%nat) (L 346049 122%nat 654%nat);
  Gate (L 345597 120%nat 90%nat) (L 174681 13%nat 240%nat) (L 174682 56%nat 314%nat) (L 345596 122%nat 653%nat);
  Gate (L 345155 120%nat 89%nat) (L 174709 13%nat 241%nat) (L 174710 56%nat 315%nat) (L 345154 122%nat 652%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 2%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate2.
