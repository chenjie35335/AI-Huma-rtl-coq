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
Module StateNextReplay5.
Definition plans := [
  Plan 21 (L 234177 847 855) (L 349716 116 418) [
    Stage (L 174452 13 391) (L 174453 57 23) (L 349517 156 461);
    Stage (L 174450 13 359) (L 174451 56 433) (L 349518 133 748);
    Stage (L 174447 13 327) (L 174448 56 401) (L 349519 132 120);
    Stage (L 174445 13 295) (L 174446 56 369) (L 349520 130 31);
    Stage (L 174443 13 263) (L 174444 56 337) (L 349521 125 208);
    Stage (L 174441 13 231) (L 174442 56 305) (L 349522 122 662);
    Stage (L 174439 13 199) (L 174440 56 273) (L 349523 120 99);
    Stage (L 174437 13 167) (L 174438 56 241) (L 349525 116 375)] (L 174435 110 499);
  Plan 22 (L 234178 847 856) (L 349285 116 419) [
    Stage (L 174478 13 392) (L 174479 57 24) (L 349075 156 460);
    Stage (L 174476 13 360) (L 174477 56 434) (L 349076 133 747);
    Stage (L 174473 13 328) (L 174474 56 402) (L 349077 132 119);
    Stage (L 174471 13 296) (L 174472 56 370) (L 349078 130 30);
    Stage (L 174469 13 264) (L 174470 56 338) (L 349079 125 207);
    Stage (L 174467 13 232) (L 174468 56 306) (L 349080 122 661);
    Stage (L 174465 13 200) (L 174466 56 274) (L 349081 120 98);
    Stage (L 174463 13 168) (L 174464 56 242) (L 349082 116 374)] (L 174461 110 500);
  Plan 23 (L 234179 847 857) (L 348870 116 420) [
    Stage (L 174504 13 393) (L 174505 57 25) (L 348674 156 459);
    Stage (L 174502 13 361) (L 174503 56 435) (L 348675 133 746);
    Stage (L 174499 13 329) (L 174501 56 403) (L 348676 132 118);
    Stage (L 174497 13 297) (L 174498 56 371) (L 348677 130 29);
    Stage (L 174495 13 265) (L 174496 56 339) (L 348678 125 206);
    Stage (L 174493 13 233) (L 174494 56 307) (L 348679 122 660);
    Stage (L 174491 13 201) (L 174492 56 275) (L 348680 120 97);
    Stage (L 174489 13 169) (L 174490 56 243) (L 348681 116 373)] (L 174487 110 501);
  Plan 24 (L 234180 847 858) (L 348450 116 421) [
    Stage (L 174530 13 394) (L 174531 57 26) (L 348267 156 458);
    Stage (L 174528 13 362) (L 174529 56 436) (L 348268 133 745);
    Stage (L 174526 13 330) (L 174527 56 404) (L 348269 132 117);
    Stage (L 174523 13 298) (L 174524 56 372) (L 348270 130 28);
    Stage (L 174521 13 266) (L 174522 56 340) (L 348271 125 205);
    Stage (L 174519 13 234) (L 174520 56 308) (L 348272 122 659);
    Stage (L 174517 13 202) (L 174518 56 276) (L 348273 120 96);
    Stage (L 174515 13 170) (L 174516 56 244) (L 348274 116 372)] (L 174513 110 502)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay5.
