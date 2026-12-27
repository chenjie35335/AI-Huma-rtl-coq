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
Module StqDataGate6.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358276 132%nat 140%nat) (L 173921 13%nat 339%nat) (L 173922 56%nat 413%nat) (L 358275 133%nat 768%nat);
  Gate (L 357846 132%nat 139%nat) (L 173947 13%nat 340%nat) (L 173948 56%nat 414%nat) (L 357845 133%nat 767%nat);
  Gate (L 357426 132%nat 138%nat) (L 173975 13%nat 341%nat) (L 173976 56%nat 415%nat) (L 357425 133%nat 766%nat);
  Gate (L 357004 132%nat 137%nat) (L 174001 13%nat 342%nat) (L 174002 56%nat 416%nat) (L 357003 133%nat 765%nat);
  Gate (L 356577 132%nat 136%nat) (L 174028 13%nat 343%nat) (L 174029 56%nat 417%nat) (L 356576 133%nat 764%nat);
  Gate (L 356125 132%nat 135%nat) (L 174056 13%nat 344%nat) (L 174057 56%nat 418%nat) (L 356124 133%nat 763%nat);
  Gate (L 355675 132%nat 134%nat) (L 174082 13%nat 345%nat) (L 174083 56%nat 419%nat) (L 355674 133%nat 762%nat);
  Gate (L 355223 132%nat 133%nat) (L 174109 13%nat 346%nat) (L 174110 56%nat 420%nat) (L 355222 133%nat 761%nat);
  Gate (L 354773 132%nat 132%nat) (L 174135 13%nat 347%nat) (L 174136 56%nat 421%nat) (L 354772 133%nat 760%nat);
  Gate (L 354335 132%nat 131%nat) (L 174161 13%nat 348%nat) (L 174162 56%nat 422%nat) (L 354334 133%nat 759%nat);
  Gate (L 353916 132%nat 130%nat) (L 174187 13%nat 349%nat) (L 174188 56%nat 423%nat) (L 353915 133%nat 758%nat);
  Gate (L 353472 132%nat 129%nat) (L 174213 13%nat 350%nat) (L 174214 56%nat 424%nat) (L 353471 133%nat 757%nat);
  Gate (L 353065 132%nat 128%nat) (L 174239 13%nat 351%nat) (L 174240 56%nat 425%nat) (L 353064 133%nat 756%nat);
  Gate (L 352640 132%nat 127%nat) (L 174265 13%nat 352%nat) (L 174266 56%nat 426%nat) (L 352639 133%nat 755%nat);
  Gate (L 352213 132%nat 126%nat) (L 174292 13%nat 353%nat) (L 174293 56%nat 427%nat) (L 352212 133%nat 754%nat);
  Gate (L 351764 132%nat 125%nat) (L 174318 13%nat 354%nat) (L 174319 56%nat 428%nat) (L 351762 133%nat 753%nat);
  Gate (L 351316 132%nat 124%nat) (L 174344 13%nat 355%nat) (L 174345 56%nat 429%nat) (L 351315 133%nat 752%nat);
  Gate (L 350858 132%nat 123%nat) (L 174371 13%nat 356%nat) (L 174372 56%nat 430%nat) (L 350857 133%nat 751%nat);
  Gate (L 350405 132%nat 122%nat) (L 174397 13%nat 357%nat) (L 174398 56%nat 431%nat) (L 350404 133%nat 750%nat);
  Gate (L 349961 132%nat 121%nat) (L 174423 13%nat 358%nat) (L 174425 56%nat 432%nat) (L 349960 133%nat 749%nat);
  Gate (L 349519 132%nat 120%nat) (L 174450 13%nat 359%nat) (L 174451 56%nat 433%nat) (L 349518 133%nat 748%nat);
  Gate (L 349077 132%nat 119%nat) (L 174476 13%nat 360%nat) (L 174477 56%nat 434%nat) (L 349076 133%nat 747%nat);
  Gate (L 348676 132%nat 118%nat) (L 174502 13%nat 361%nat) (L 174503 56%nat 435%nat) (L 348675 133%nat 746%nat);
  Gate (L 348269 132%nat 117%nat) (L 174528 13%nat 362%nat) (L 174529 56%nat 436%nat) (L 348268 133%nat 745%nat);
  Gate (L 347851 132%nat 116%nat) (L 174554 13%nat 363%nat) (L 174555 56%nat 437%nat) (L 347850 133%nat 744%nat);
  Gate (L 347400 132%nat 115%nat) (L 174582 13%nat 364%nat) (L 174583 56%nat 438%nat) (L 347399 133%nat 743%nat);
  Gate (L 346948 132%nat 114%nat) (L 174608 13%nat 365%nat) (L 174609 56%nat 439%nat) (L 346947 133%nat 742%nat);
  Gate (L 346505 132%nat 113%nat) (L 174634 13%nat 366%nat) (L 174635 56%nat 440%nat) (L 346504 133%nat 741%nat);
  Gate (L 346046 132%nat 112%nat) (L 174662 13%nat 367%nat) (L 174663 56%nat 441%nat) (L 346045 133%nat 740%nat);
  Gate (L 345592 132%nat 111%nat) (L 174690 13%nat 368%nat) (L 174692 57%nat 0%nat) (L 345591 133%nat 739%nat);
  Gate (L 345150 132%nat 110%nat) (L 174719 13%nat 369%nat) (L 174720 57%nat 1%nat) (L 345149 133%nat 738%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 6%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate6.
