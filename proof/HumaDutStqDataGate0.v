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
Module StqDataGate0.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 234175 847%nat 853%nat) (L 173907 13%nat 147%nat) (L 173908 56%nat 221%nat) (L 358282 116%nat 395%nat);
  Gate (L 234186 847%nat 864%nat) (L 173935 13%nat 148%nat) (L 173936 56%nat 222%nat) (L 357851 116%nat 394%nat);
  Gate (L 234189 847%nat 867%nat) (L 173961 13%nat 149%nat) (L 173962 56%nat 223%nat) (L 357432 116%nat 393%nat);
  Gate (L 234190 847%nat 868%nat) (L 173987 13%nat 150%nat) (L 173988 56%nat 224%nat) (L 357010 116%nat 392%nat);
  Gate (L 234191 847%nat 869%nat) (L 174015 13%nat 151%nat) (L 174016 56%nat 225%nat) (L 356583 116%nat 391%nat);
  Gate (L 234192 847%nat 870%nat) (L 174042 13%nat 152%nat) (L 174043 56%nat 226%nat) (L 356131 116%nat 390%nat);
  Gate (L 234193 847%nat 871%nat) (L 174068 13%nat 153%nat) (L 174069 56%nat 227%nat) (L 355681 116%nat 389%nat);
  Gate (L 234194 847%nat 872%nat) (L 174097 13%nat 154%nat) (L 174098 56%nat 228%nat) (L 355229 116%nat 388%nat);
  Gate (L 234195 847%nat 873%nat) (L 174122 13%nat 155%nat) (L 174123 56%nat 229%nat) (L 354778 116%nat 387%nat);
  Gate (L 234165 847%nat 843%nat) (L 174148 13%nat 156%nat) (L 174149 56%nat 230%nat) (L 354340 116%nat 386%nat);
  Gate (L 234166 847%nat 844%nat) (L 174174 13%nat 157%nat) (L 174175 56%nat 231%nat) (L 353921 116%nat 385%nat);
  Gate (L 234167 847%nat 845%nat) (L 174200 13%nat 158%nat) (L 174201 56%nat 232%nat) (L 353477 116%nat 384%nat);
  Gate (L 234168 847%nat 846%nat) (L 174226 13%nat 159%nat) (L 174227 56%nat 233%nat) (L 353071 116%nat 383%nat);
  Gate (L 234169 847%nat 847%nat) (L 174252 13%nat 160%nat) (L 174253 56%nat 234%nat) (L 352645 116%nat 382%nat);
  Gate (L 234170 847%nat 848%nat) (L 174278 13%nat 161%nat) (L 174279 56%nat 235%nat) (L 352219 116%nat 381%nat);
  Gate (L 234171 847%nat 849%nat) (L 174305 13%nat 162%nat) (L 174306 56%nat 236%nat) (L 351769 116%nat 380%nat);
  Gate (L 234172 847%nat 850%nat) (L 174331 13%nat 163%nat) (L 174332 56%nat 237%nat) (L 351321 116%nat 379%nat);
  Gate (L 234173 847%nat 851%nat) (L 174358 13%nat 164%nat) (L 174360 56%nat 238%nat) (L 350863 116%nat 378%nat);
  Gate (L 234174 847%nat 852%nat) (L 174385 13%nat 165%nat) (L 174386 56%nat 239%nat) (L 350411 116%nat 377%nat);
  Gate (L 234176 847%nat 854%nat) (L 174411 13%nat 166%nat) (L 174412 56%nat 240%nat) (L 349967 116%nat 376%nat);
  Gate (L 234177 847%nat 855%nat) (L 174437 13%nat 167%nat) (L 174438 56%nat 241%nat) (L 349525 116%nat 375%nat);
  Gate (L 234178 847%nat 856%nat) (L 174463 13%nat 168%nat) (L 174464 56%nat 242%nat) (L 349082 116%nat 374%nat);
  Gate (L 234179 847%nat 857%nat) (L 174489 13%nat 169%nat) (L 174490 56%nat 243%nat) (L 348681 116%nat 373%nat);
  Gate (L 234180 847%nat 858%nat) (L 174515 13%nat 170%nat) (L 174516 56%nat 244%nat) (L 348274 116%nat 372%nat);
  Gate (L 234181 847%nat 859%nat) (L 174540 13%nat 171%nat) (L 174541 56%nat 245%nat) (L 347856 116%nat 371%nat);
  Gate (L 234182 847%nat 860%nat) (L 174568 13%nat 172%nat) (L 174569 56%nat 246%nat) (L 347406 116%nat 370%nat);
  Gate (L 234183 847%nat 861%nat) (L 174596 13%nat 173%nat) (L 174597 56%nat 247%nat) (L 346954 116%nat 369%nat);
  Gate (L 234184 847%nat 862%nat) (L 174620 13%nat 174%nat) (L 174622 56%nat 248%nat) (L 346510 116%nat 368%nat);
  Gate (L 234185 847%nat 863%nat) (L 174649 13%nat 175%nat) (L 174650 56%nat 249%nat) (L 346051 116%nat 367%nat);
  Gate (L 234187 847%nat 865%nat) (L 174677 13%nat 176%nat) (L 174678 56%nat 250%nat) (L 345598 116%nat 366%nat);
  Gate (L 234188 847%nat 866%nat) (L 174705 13%nat 177%nat) (L 174706 56%nat 251%nat) (L 345156 116%nat 365%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 0%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate0.
