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
Module StqDataGate3.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358280 122%nat 682%nat) (L 173914 13%nat 243%nat) (L 173915 56%nat 317%nat) (L 358279 125%nat 228%nat);
  Gate (L 357849 122%nat 681%nat) (L 173941 13%nat 244%nat) (L 173942 56%nat 318%nat) (L 357848 125%nat 227%nat);
  Gate (L 357430 122%nat 680%nat) (L 173968 13%nat 245%nat) (L 173969 56%nat 319%nat) (L 357428 125%nat 226%nat);
  Gate (L 357007 122%nat 679%nat) (L 173994 13%nat 246%nat) (L 173995 56%nat 320%nat) (L 357006 125%nat 225%nat);
  Gate (L 356581 122%nat 678%nat) (L 174021 13%nat 247%nat) (L 174022 56%nat 321%nat) (L 356579 125%nat 224%nat);
  Gate (L 356129 122%nat 677%nat) (L 174049 13%nat 248%nat) (L 174050 56%nat 322%nat) (L 356128 125%nat 223%nat);
  Gate (L 355679 122%nat 676%nat) (L 174075 13%nat 249%nat) (L 174076 56%nat 323%nat) (L 355678 125%nat 222%nat);
  Gate (L 355226 122%nat 675%nat) (L 174103 13%nat 250%nat) (L 174104 56%nat 324%nat) (L 355225 125%nat 221%nat);
  Gate (L 354776 122%nat 674%nat) (L 174128 13%nat 251%nat) (L 174130 56%nat 325%nat) (L 354775 125%nat 220%nat);
  Gate (L 354338 122%nat 673%nat) (L 174155 13%nat 252%nat) (L 174156 56%nat 326%nat) (L 354337 125%nat 219%nat);
  Gate (L 353919 122%nat 672%nat) (L 174181 13%nat 253%nat) (L 174182 56%nat 327%nat) (L 353918 125%nat 218%nat);
  Gate (L 353475 122%nat 671%nat) (L 174207 13%nat 254%nat) (L 174208 56%nat 328%nat) (L 353474 125%nat 217%nat);
  Gate (L 353069 122%nat 670%nat) (L 174233 13%nat 255%nat) (L 174234 56%nat 329%nat) (L 353068 125%nat 216%nat);
  Gate (L 352643 122%nat 669%nat) (L 174259 13%nat 256%nat) (L 174260 56%nat 330%nat) (L 352642 125%nat 215%nat);
  Gate (L 352217 122%nat 668%nat) (L 174286 13%nat 257%nat) (L 174287 56%nat 331%nat) (L 352216 125%nat 214%nat);
  Gate (L 351767 122%nat 667%nat) (L 174312 13%nat 258%nat) (L 174313 56%nat 332%nat) (L 351766 125%nat 213%nat);
  Gate (L 351319 122%nat 666%nat) (L 174338 13%nat 259%nat) (L 174339 56%nat 333%nat) (L 351318 125%nat 212%nat);
  Gate (L 350861 122%nat 665%nat) (L 174365 13%nat 260%nat) (L 174366 56%nat 334%nat) (L 350860 125%nat 211%nat);
  Gate (L 350409 122%nat 664%nat) (L 174391 13%nat 261%nat) (L 174392 56%nat 335%nat) (L 350408 125%nat 210%nat);
  Gate (L 349965 122%nat 663%nat) (L 174417 13%nat 262%nat) (L 174418 56%nat 336%nat) (L 349964 125%nat 209%nat);
  Gate (L 349522 122%nat 662%nat) (L 174443 13%nat 263%nat) (L 174444 56%nat 337%nat) (L 349521 125%nat 208%nat);
  Gate (L 349080 122%nat 661%nat) (L 174469 13%nat 264%nat) (L 174470 56%nat 338%nat) (L 349079 125%nat 207%nat);
  Gate (L 348679 122%nat 660%nat) (L 174495 13%nat 265%nat) (L 174496 56%nat 339%nat) (L 348678 125%nat 206%nat);
  Gate (L 348272 122%nat 659%nat) (L 174521 13%nat 266%nat) (L 174522 56%nat 340%nat) (L 348271 125%nat 205%nat);
  Gate (L 347854 122%nat 658%nat) (L 174547 13%nat 267%nat) (L 174548 56%nat 341%nat) (L 347853 125%nat 204%nat);
  Gate (L 347404 122%nat 657%nat) (L 174575 13%nat 268%nat) (L 174576 56%nat 342%nat) (L 347402 125%nat 203%nat);
  Gate (L 346952 122%nat 656%nat) (L 174602 13%nat 269%nat) (L 174603 56%nat 343%nat) (L 346951 125%nat 202%nat);
  Gate (L 346508 122%nat 655%nat) (L 174627 13%nat 270%nat) (L 174628 56%nat 344%nat) (L 346507 125%nat 201%nat);
  Gate (L 346049 122%nat 654%nat) (L 174655 13%nat 271%nat) (L 174657 56%nat 345%nat) (L 346048 125%nat 200%nat);
  Gate (L 345596 122%nat 653%nat) (L 174684 13%nat 272%nat) (L 174685 56%nat 346%nat) (L 345594 125%nat 199%nat);
  Gate (L 345154 122%nat 652%nat) (L 174712 13%nat 273%nat) (L 174713 56%nat 347%nat) (L 345153 125%nat 198%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 3%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate3.
