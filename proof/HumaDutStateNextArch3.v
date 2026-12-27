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
Module StateNextArch3.
Definition ports := [
  Port (L 256551 863 469) (L 174533 15 175) (L 174534 15 176) (L 174535 66 9) (L 174536 66 10)
       (L 174537 102 101) (L 174538 106 206) (L 174539 110 503) (L 364108 0 1786) (L 364109 0 1787);
  Port (L 256552 863 470) (L 174560 15 177) (L 174561 15 178) (L 174562 66 11) (L 174563 66 12)
       (L 174564 102 102) (L 174566 106 207) (L 174567 110 504) (L 364110 0 1788) (L 364111 0 1789);
  Port (L 256553 863 471) (L 174588 15 179) (L 174589 15 180) (L 174590 66 13) (L 174591 66 14)
       (L 174593 102 103) (L 174594 106 208) (L 174595 110 505) (L 364112 0 1790) (L 364113 0 1791);
  Port (L 256554 863 472) (L 174613 15 181) (L 174614 15 182) (L 174615 66 15) (L 174616 66 16)
       (L 174617 102 104) (L 174618 106 209) (L 174619 110 506) (L 364114 0 1792) (L 364115 0 1793);
  Port (L 256555 863 473) (L 174640 15 183) (L 174641 15 184) (L 174643 66 17) (L 174644 66 18)
       (L 174645 102 105) (L 174646 106 210) (L 174647 110 507) (L 364116 0 1794) (L 364117 0 1795);
  Port (L 256557 863 475) (L 174668 15 185) (L 174670 15 186) (L 174671 66 19) (L 174672 66 20)
       (L 174673 102 106) (L 174674 106 211) (L 174675 110 508) (L 364118 0 1796) (L 364119 0 1797);
  Port (L 256558 863 476) (L 174696 15 187) (L 174698 15 188) (L 174699 66 21) (L 174700 66 22)
       (L 174701 102 107) (L 174702 106 212) (L 174703 110 509) (L 364120 0 1798) (L 364121 0 1799)].
Lemma checked : Forall (fun p => atwidth (tag p) 7 /\ wired p) ports.
Proof. do 7 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextArch3.
