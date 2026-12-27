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
From Huma Require Import HumaDutReadZero HumaDutPrfPort.
Import Bus ReadZero PrfPort.
Module StateNextArch2.
Definition ports := [
  Port (L 256542 863 460) (L 174324 15 159) (L 174325 15 160) (L 174326 65 27) (L 174327 65 28)
       (L 174328 102 93) (L 174329 106 198) (L 174330 110 495) (L 364092 0 1770) (L 364093 0 1771);
  Port (L 256543 863 461) (L 174351 15 161) (L 174352 15 162) (L 174353 65 29) (L 174354 65 30)
       (L 174355 102 94) (L 174356 106 199) (L 174357 110 496) (L 364094 0 1772) (L 364095 0 1773);
  Port (L 256544 863 462) (L 174377 15 163) (L 174378 15 164) (L 174379 65 31) (L 174380 65 32)
       (L 174381 102 95) (L 174382 106 200) (L 174383 110 497) (L 364096 0 1774) (L 364097 0 1775);
  Port (L 256546 863 464) (L 174403 15 165) (L 174404 15 166) (L 174405 65 33) (L 174406 66 0)
       (L 174407 102 96) (L 174408 106 201) (L 174409 110 498) (L 364098 0 1776) (L 364099 0 1777);
  Port (L 256547 863 465) (L 174429 15 167) (L 174430 15 168) (L 174431 66 1) (L 174432 66 2)
       (L 174433 102 97) (L 174434 106 202) (L 174435 110 499) (L 364100 0 1778) (L 364101 0 1779);
  Port (L 256548 863 466) (L 174455 15 169) (L 174456 15 170) (L 174457 66 3) (L 174458 66 4)
       (L 174459 102 98) (L 174460 106 203) (L 174461 110 500) (L 364102 0 1780) (L 364103 0 1781);
  Port (L 256549 863 467) (L 174481 15 171) (L 174482 15 172) (L 174483 66 5) (L 174484 66 6)
       (L 174485 102 99) (L 174486 106 204) (L 174487 110 501) (L 364104 0 1782) (L 364105 0 1783);
  Port (L 256550 863 468) (L 174507 15 173) (L 174508 15 174) (L 174509 66 7) (L 174510 66 8)
       (L 174511 102 100) (L 174512 106 205) (L 174513 110 502) (L 364106 0 1784) (L 364107 0 1785)].
Lemma checked : Forall (fun p => atwidth (tag p) 7 /\ wired p) ports.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextArch2.
