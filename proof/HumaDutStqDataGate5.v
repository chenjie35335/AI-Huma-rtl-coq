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
Module StqDataGate5.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358277 130%nat 51%nat) (L 173918 13%nat 307%nat) (L 173919 56%nat 381%nat) (L 358276 132%nat 140%nat);
  Gate (L 357847 130%nat 50%nat) (L 173945 13%nat 308%nat) (L 173946 56%nat 382%nat) (L 357846 132%nat 139%nat);
  Gate (L 357427 130%nat 49%nat) (L 173972 13%nat 309%nat) (L 173974 56%nat 383%nat) (L 357426 132%nat 138%nat);
  Gate (L 357005 130%nat 48%nat) (L 173999 13%nat 310%nat) (L 174000 56%nat 384%nat) (L 357004 132%nat 137%nat);
  Gate (L 356578 130%nat 47%nat) (L 174026 13%nat 311%nat) (L 174027 56%nat 385%nat) (L 356577 132%nat 136%nat);
  Gate (L 356126 130%nat 46%nat) (L 174054 13%nat 312%nat) (L 174055 56%nat 386%nat) (L 356125 132%nat 135%nat);
  Gate (L 355676 130%nat 45%nat) (L 174080 13%nat 313%nat) (L 174081 56%nat 387%nat) (L 355675 132%nat 134%nat);
  Gate (L 355224 130%nat 44%nat) (L 174107 13%nat 314%nat) (L 174108 56%nat 388%nat) (L 355223 132%nat 133%nat);
  Gate (L 354774 130%nat 43%nat) (L 174133 13%nat 315%nat) (L 174134 56%nat 389%nat) (L 354773 132%nat 132%nat);
  Gate (L 354336 130%nat 42%nat) (L 174159 13%nat 316%nat) (L 174160 56%nat 390%nat) (L 354335 132%nat 131%nat);
  Gate (L 353917 130%nat 41%nat) (L 174185 13%nat 317%nat) (L 174186 56%nat 391%nat) (L 353916 132%nat 130%nat);
  Gate (L 353473 130%nat 40%nat) (L 174211 13%nat 318%nat) (L 174212 56%nat 392%nat) (L 353472 132%nat 129%nat);
  Gate (L 353067 130%nat 39%nat) (L 174237 13%nat 319%nat) (L 174238 56%nat 393%nat) (L 353065 132%nat 128%nat);
  Gate (L 352641 130%nat 38%nat) (L 174263 13%nat 320%nat) (L 174264 56%nat 394%nat) (L 352640 132%nat 127%nat);
  Gate (L 352215 130%nat 37%nat) (L 174290 13%nat 321%nat) (L 174291 56%nat 395%nat) (L 352213 132%nat 126%nat);
  Gate (L 351765 130%nat 36%nat) (L 174316 13%nat 322%nat) (L 174317 56%nat 396%nat) (L 351764 132%nat 125%nat);
  Gate (L 351317 130%nat 35%nat) (L 174342 13%nat 323%nat) (L 174343 56%nat 397%nat) (L 351316 132%nat 124%nat);
  Gate (L 350859 130%nat 34%nat) (L 174369 13%nat 324%nat) (L 174370 56%nat 398%nat) (L 350858 132%nat 123%nat);
  Gate (L 350406 130%nat 33%nat) (L 174395 13%nat 325%nat) (L 174396 56%nat 399%nat) (L 350405 132%nat 122%nat);
  Gate (L 349963 130%nat 32%nat) (L 174421 13%nat 326%nat) (L 174422 56%nat 400%nat) (L 349961 132%nat 121%nat);
  Gate (L 349520 130%nat 31%nat) (L 174447 13%nat 327%nat) (L 174448 56%nat 401%nat) (L 349519 132%nat 120%nat);
  Gate (L 349078 130%nat 30%nat) (L 174473 13%nat 328%nat) (L 174474 56%nat 402%nat) (L 349077 132%nat 119%nat);
  Gate (L 348677 130%nat 29%nat) (L 174499 13%nat 329%nat) (L 174501 56%nat 403%nat) (L 348676 132%nat 118%nat);
  Gate (L 348270 130%nat 28%nat) (L 174526 13%nat 330%nat) (L 174527 56%nat 404%nat) (L 348269 132%nat 117%nat);
  Gate (L 347852 130%nat 27%nat) (L 174552 13%nat 331%nat) (L 174553 56%nat 405%nat) (L 347851 132%nat 116%nat);
  Gate (L 347401 130%nat 26%nat) (L 174580 13%nat 332%nat) (L 174581 56%nat 406%nat) (L 347400 132%nat 115%nat);
  Gate (L 346950 130%nat 25%nat) (L 174606 13%nat 333%nat) (L 174607 56%nat 407%nat) (L 346948 132%nat 114%nat);
  Gate (L 346506 130%nat 24%nat) (L 174632 13%nat 334%nat) (L 174633 56%nat 408%nat) (L 346505 132%nat 113%nat);
  Gate (L 346047 130%nat 23%nat) (L 174660 13%nat 335%nat) (L 174661 56%nat 409%nat) (L 346046 132%nat 112%nat);
  Gate (L 345593 130%nat 22%nat) (L 174688 13%nat 336%nat) (L 174689 56%nat 410%nat) (L 345592 132%nat 111%nat);
  Gate (L 345151 130%nat 21%nat) (L 174716 13%nat 337%nat) (L 174717 56%nat 411%nat) (L 345150 132%nat 110%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 5%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate5.
