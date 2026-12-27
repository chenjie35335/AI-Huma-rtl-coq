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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan.
Import StateNextPlan.
Module StateNextReplay7.
Definition plans := [
  Plan 29 (L 234185 847 863) (L 346253 117 0) [
    Stage (L 174665 13 399) (L 174666 57 31) (L 346043 156 453);
    Stage (L 174662 13 367) (L 174663 56 441) (L 346045 133 740);
    Stage (L 174660 13 335) (L 174661 56 409) (L 346046 132 112);
    Stage (L 174658 13 303) (L 174659 56 377) (L 346047 130 23);
    Stage (L 174655 13 271) (L 174657 56 345) (L 346048 125 200);
    Stage (L 174653 13 239) (L 174654 56 313) (L 346049 122 654);
    Stage (L 174651 13 207) (L 174652 56 281) (L 346050 120 91);
    Stage (L 174649 13 175) (L 174650 56 249) (L 346051 116 367)] (L 174647 110 507);
  Plan 30 (L 234187 847 865) (L 345806 117 1) [
    Stage (L 174693 13 400) (L 174694 57 32) (L 345590 156 452);
    Stage (L 174690 13 368) (L 174692 57 0) (L 345591 133 739);
    Stage (L 174688 13 336) (L 174689 56 410) (L 345592 132 111);
    Stage (L 174686 13 304) (L 174687 56 378) (L 345593 130 22);
    Stage (L 174684 13 272) (L 174685 56 346) (L 345594 125 199);
    Stage (L 174681 13 240) (L 174682 56 314) (L 345596 122 653);
    Stage (L 174679 13 208) (L 174680 56 282) (L 345597 120 90);
    Stage (L 174677 13 176) (L 174678 56 250) (L 345598 116 366)] (L 174675 110 508);
  Plan 31 (L 234188 847 866) (L 345347 117 2) [
    Stage (L 174721 13 401) (L 174722 57 33) (L 345148 156 451);
    Stage (L 174719 13 369) (L 174720 57 1) (L 345149 133 738);
    Stage (L 174716 13 337) (L 174717 56 411) (L 345150 132 110);
    Stage (L 174714 13 305) (L 174715 56 379) (L 345151 130 21);
    Stage (L 174712 13 273) (L 174713 56 347) (L 345153 125 198);
    Stage (L 174709 13 241) (L 174710 56 315) (L 345154 122 652);
    Stage (L 174707 13 209) (L 174708 56 283) (L 345155 120 89);
    Stage (L 174705 13 177) (L 174706 56 251) (L 345156 116 365)] (L 174703 110 509)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 3 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay7.
