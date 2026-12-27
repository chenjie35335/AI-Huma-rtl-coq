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
Module StqDataGate4.
Import Bus ReadZero StqDataGate.
Definition table := [
  Gate (L 358279 125%nat 228%nat) (L 173916 13%nat 275%nat) (L 173917 56%nat 349%nat) (L 358277 130%nat 51%nat);
  Gate (L 357848 125%nat 227%nat) (L 173943 13%nat 276%nat) (L 173944 56%nat 350%nat) (L 357847 130%nat 50%nat);
  Gate (L 357428 125%nat 226%nat) (L 173970 13%nat 277%nat) (L 173971 56%nat 351%nat) (L 357427 130%nat 49%nat);
  Gate (L 357006 125%nat 225%nat) (L 173996 13%nat 278%nat) (L 173997 56%nat 352%nat) (L 357005 130%nat 48%nat);
  Gate (L 356579 125%nat 224%nat) (L 174023 13%nat 279%nat) (L 174024 56%nat 353%nat) (L 356578 130%nat 47%nat);
  Gate (L 356128 125%nat 223%nat) (L 174051 13%nat 280%nat) (L 174053 56%nat 354%nat) (L 356126 130%nat 46%nat);
  Gate (L 355678 125%nat 222%nat) (L 174078 13%nat 281%nat) (L 174079 56%nat 355%nat) (L 355676 130%nat 45%nat);
  Gate (L 355225 125%nat 221%nat) (L 174105 13%nat 282%nat) (L 174106 56%nat 356%nat) (L 355224 130%nat 44%nat);
  Gate (L 354775 125%nat 220%nat) (L 174131 13%nat 283%nat) (L 174132 56%nat 357%nat) (L 354774 130%nat 43%nat);
  Gate (L 354337 125%nat 219%nat) (L 174157 13%nat 284%nat) (L 174158 56%nat 358%nat) (L 354336 130%nat 42%nat);
  Gate (L 353918 125%nat 218%nat) (L 174183 13%nat 285%nat) (L 174184 56%nat 359%nat) (L 353917 130%nat 41%nat);
  Gate (L 353474 125%nat 217%nat) (L 174209 13%nat 286%nat) (L 174210 56%nat 360%nat) (L 353473 130%nat 40%nat);
  Gate (L 353068 125%nat 216%nat) (L 174235 13%nat 287%nat) (L 174236 56%nat 361%nat) (L 353067 130%nat 39%nat);
  Gate (L 352642 125%nat 215%nat) (L 174261 13%nat 288%nat) (L 174262 56%nat 362%nat) (L 352641 130%nat 38%nat);
  Gate (L 352216 125%nat 214%nat) (L 174288 13%nat 289%nat) (L 174289 56%nat 363%nat) (L 352215 130%nat 37%nat);
  Gate (L 351766 125%nat 213%nat) (L 174314 13%nat 290%nat) (L 174315 56%nat 364%nat) (L 351765 130%nat 36%nat);
  Gate (L 351318 125%nat 212%nat) (L 174340 13%nat 291%nat) (L 174341 56%nat 365%nat) (L 351317 130%nat 35%nat);
  Gate (L 350860 125%nat 211%nat) (L 174367 13%nat 292%nat) (L 174368 56%nat 366%nat) (L 350859 130%nat 34%nat);
  Gate (L 350408 125%nat 210%nat) (L 174393 13%nat 293%nat) (L 174394 56%nat 367%nat) (L 350406 130%nat 33%nat);
  Gate (L 349964 125%nat 209%nat) (L 174419 13%nat 294%nat) (L 174420 56%nat 368%nat) (L 349963 130%nat 32%nat);
  Gate (L 349521 125%nat 208%nat) (L 174445 13%nat 295%nat) (L 174446 56%nat 369%nat) (L 349520 130%nat 31%nat);
  Gate (L 349079 125%nat 207%nat) (L 174471 13%nat 296%nat) (L 174472 56%nat 370%nat) (L 349078 130%nat 30%nat);
  Gate (L 348678 125%nat 206%nat) (L 174497 13%nat 297%nat) (L 174498 56%nat 371%nat) (L 348677 130%nat 29%nat);
  Gate (L 348271 125%nat 205%nat) (L 174523 13%nat 298%nat) (L 174524 56%nat 372%nat) (L 348270 130%nat 28%nat);
  Gate (L 347853 125%nat 204%nat) (L 174549 13%nat 299%nat) (L 174550 56%nat 373%nat) (L 347852 130%nat 27%nat);
  Gate (L 347402 125%nat 203%nat) (L 174577 13%nat 300%nat) (L 174579 56%nat 374%nat) (L 347401 130%nat 26%nat);
  Gate (L 346951 125%nat 202%nat) (L 174604 13%nat 301%nat) (L 174605 56%nat 375%nat) (L 346950 130%nat 25%nat);
  Gate (L 346507 125%nat 201%nat) (L 174630 13%nat 302%nat) (L 174631 56%nat 376%nat) (L 346506 130%nat 24%nat);
  Gate (L 346048 125%nat 200%nat) (L 174658 13%nat 303%nat) (L 174659 56%nat 377%nat) (L 346047 130%nat 23%nat);
  Gate (L 345594 125%nat 199%nat) (L 174686 13%nat 304%nat) (L 174687 56%nat 378%nat) (L 345593 130%nat 22%nat);
  Gate (L 345153 125%nat 198%nat) (L 174714 13%nat 305%nat) (L 174715 56%nat 379%nat) (L 345151 130%nat 21%nat)].
Definition entry r := nth (Z.to_nat (r-1)) table (Gate origin origin origin origin).
Lemma checked r : 0<r<32 -> valid 4%nat r (entry r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [split; [vm_compute;repeat constructor|intro;split;reflexivity]|]). lia.
Qed.
End StqDataGate4.
