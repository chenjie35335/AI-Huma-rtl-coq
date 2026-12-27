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
Module StateNextReplay6.
Definition plans := [
  Plan 25 (L 234181 847 859) (L 348058 116 422) [
    Stage (L 174556 13 395) (L 174557 57 27) (L 347849 156 457);
    Stage (L 174554 13 363) (L 174555 56 437) (L 347850 133 744);
    Stage (L 174552 13 331) (L 174553 56 405) (L 347851 132 116);
    Stage (L 174549 13 299) (L 174550 56 373) (L 347852 130 27);
    Stage (L 174547 13 267) (L 174548 56 341) (L 347853 125 204);
    Stage (L 174545 13 235) (L 174546 56 309) (L 347854 122 658);
    Stage (L 174542 13 203) (L 174544 56 277) (L 347855 120 95);
    Stage (L 174540 13 171) (L 174541 56 245) (L 347856 116 371)] (L 174539 110 503);
  Plan 26 (L 234182 847 860) (L 347610 116 423) [
    Stage (L 174584 13 396) (L 174585 57 28) (L 347398 156 456);
    Stage (L 174582 13 364) (L 174583 56 438) (L 347399 133 743);
    Stage (L 174580 13 332) (L 174581 56 406) (L 347400 132 115);
    Stage (L 174577 13 300) (L 174579 56 374) (L 347401 130 26);
    Stage (L 174575 13 268) (L 174576 56 342) (L 347402 125 203);
    Stage (L 174573 13 236) (L 174574 56 310) (L 347404 122 657);
    Stage (L 174571 13 204) (L 174572 56 278) (L 347405 120 94);
    Stage (L 174568 13 172) (L 174569 56 246) (L 347406 116 370)] (L 174567 110 504);
  Plan 27 (L 234183 847 861) (L 347160 116 424) [
    Stage (L 174610 13 397) (L 174611 57 29) (L 346946 156 455);
    Stage (L 174608 13 365) (L 174609 56 439) (L 346947 133 742);
    Stage (L 174606 13 333) (L 174607 56 407) (L 346948 132 114);
    Stage (L 174604 13 301) (L 174605 56 375) (L 346950 130 25);
    Stage (L 174602 13 269) (L 174603 56 343) (L 346951 125 202);
    Stage (L 174600 13 237) (L 174601 56 311) (L 346952 122 656);
    Stage (L 174598 13 205) (L 174599 56 279) (L 346953 120 93);
    Stage (L 174596 13 173) (L 174597 56 247) (L 346954 116 369)] (L 174595 110 505);
  Plan 28 (L 234184 847 862) (L 346715 116 425) [
    Stage (L 174637 13 398) (L 174638 57 30) (L 346503 156 454);
    Stage (L 174634 13 366) (L 174635 56 440) (L 346504 133 741);
    Stage (L 174632 13 334) (L 174633 56 408) (L 346505 132 113);
    Stage (L 174630 13 302) (L 174631 56 376) (L 346506 130 24);
    Stage (L 174627 13 270) (L 174628 56 344) (L 346507 125 201);
    Stage (L 174625 13 238) (L 174626 56 312) (L 346508 122 655);
    Stage (L 174623 13 206) (L 174624 56 280) (L 346509 120 92);
    Stage (L 174620 13 174) (L 174622 56 248) (L 346510 116 368)] (L 174619 110 506)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay6.
