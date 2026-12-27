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
Module StqDataGate1.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358282 116%nat 395%nat) (L 173909 13%nat 179%nat) (L 173910 56%nat 253%nat) (L 358281 120%nat 119%nat);
  Gate (L 357851 116%nat 394%nat) (L 173937 13%nat 180%nat) (L 173938 56%nat 254%nat) (L 357850 120%nat 118%nat);
  Gate (L 357432 116%nat 393%nat) (L 173963 13%nat 181%nat) (L 173964 56%nat 255%nat) (L 357431 120%nat 117%nat);
  Gate (L 357010 116%nat 392%nat) (L 173989 13%nat 182%nat) (L 173990 56%nat 256%nat) (L 357009 120%nat 116%nat);
  Gate (L 356583 116%nat 391%nat) (L 174017 13%nat 183%nat) (L 174018 56%nat 257%nat) (L 356582 120%nat 115%nat);
  Gate (L 356131 116%nat 390%nat) (L 174045 13%nat 184%nat) (L 174046 56%nat 258%nat) (L 356130 120%nat 114%nat);
  Gate (L 355681 116%nat 389%nat) (L 174071 13%nat 185%nat) (L 174072 56%nat 259%nat) (L 355680 120%nat 113%nat);
  Gate (L 355229 116%nat 388%nat) (L 174099 13%nat 186%nat) (L 174100 56%nat 260%nat) (L 355227 120%nat 112%nat);
  Gate (L 354778 116%nat 387%nat) (L 174124 13%nat 187%nat) (L 174125 56%nat 261%nat) (L 354777 120%nat 111%nat);
  Gate (L 354340 116%nat 386%nat) (L 174150 13%nat 188%nat) (L 174151 56%nat 262%nat) (L 354339 120%nat 110%nat);
  Gate (L 353921 116%nat 385%nat) (L 174176 13%nat 189%nat) (L 174177 56%nat 263%nat) (L 353920 120%nat 109%nat);
  Gate (L 353477 116%nat 384%nat) (L 174202 13%nat 190%nat) (L 174203 56%nat 264%nat) (L 353476 120%nat 108%nat);
  Gate (L 353071 116%nat 383%nat) (L 174228 13%nat 191%nat) (L 174229 56%nat 265%nat) (L 353070 120%nat 107%nat);
  Gate (L 352645 116%nat 382%nat) (L 174254 13%nat 192%nat) (L 174255 56%nat 266%nat) (L 352644 120%nat 106%nat);
  Gate (L 352219 116%nat 381%nat) (L 174280 13%nat 193%nat) (L 174283 56%nat 267%nat) (L 352218 120%nat 105%nat);
  Gate (L 351769 116%nat 380%nat) (L 174308 13%nat 194%nat) (L 174309 56%nat 268%nat) (L 351768 120%nat 104%nat);
  Gate (L 351321 116%nat 379%nat) (L 174334 13%nat 195%nat) (L 174335 56%nat 269%nat) (L 351320 120%nat 103%nat);
  Gate (L 350863 116%nat 378%nat) (L 174361 13%nat 196%nat) (L 174362 56%nat 270%nat) (L 350862 120%nat 102%nat);
  Gate (L 350411 116%nat 377%nat) (L 174387 13%nat 197%nat) (L 174388 56%nat 271%nat) (L 350410 120%nat 101%nat);
  Gate (L 349967 116%nat 376%nat) (L 174413 13%nat 198%nat) (L 174414 56%nat 272%nat) (L 349966 120%nat 100%nat);
  Gate (L 349525 116%nat 375%nat) (L 174439 13%nat 199%nat) (L 174440 56%nat 273%nat) (L 349523 120%nat 99%nat);
  Gate (L 349082 116%nat 374%nat) (L 174465 13%nat 200%nat) (L 174466 56%nat 274%nat) (L 349081 120%nat 98%nat);
  Gate (L 348681 116%nat 373%nat) (L 174491 13%nat 201%nat) (L 174492 56%nat 275%nat) (L 348680 120%nat 97%nat);
  Gate (L 348274 116%nat 372%nat) (L 174517 13%nat 202%nat) (L 174518 56%nat 276%nat) (L 348273 120%nat 96%nat);
  Gate (L 347856 116%nat 371%nat) (L 174542 13%nat 203%nat) (L 174544 56%nat 277%nat) (L 347855 120%nat 95%nat);
  Gate (L 347406 116%nat 370%nat) (L 174571 13%nat 204%nat) (L 174572 56%nat 278%nat) (L 347405 120%nat 94%nat);
  Gate (L 346954 116%nat 369%nat) (L 174598 13%nat 205%nat) (L 174599 56%nat 279%nat) (L 346953 120%nat 93%nat);
  Gate (L 346510 116%nat 368%nat) (L 174623 13%nat 206%nat) (L 174624 56%nat 280%nat) (L 346509 120%nat 92%nat);
  Gate (L 346051 116%nat 367%nat) (L 174651 13%nat 207%nat) (L 174652 56%nat 281%nat) (L 346050 120%nat 91%nat);
  Gate (L 345598 116%nat 366%nat) (L 174679 13%nat 208%nat) (L 174680 56%nat 282%nat) (L 345597 120%nat 90%nat);
  Gate (L 345156 116%nat 365%nat) (L 174707 13%nat 209%nat) (L 174708 56%nat 283%nat) (L 345155 120%nat 89%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 1%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate1.
