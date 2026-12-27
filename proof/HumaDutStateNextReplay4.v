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
Module StateNextReplay4.
Definition plans := [
  Plan 17 (L 234172 847 850) (L 351520 116 414) [
    Stage (L 174346 13 387) (L 174349 57 19) (L 351313 156 465);
    Stage (L 174344 13 355) (L 174345 56 429) (L 351315 133 752);
    Stage (L 174342 13 323) (L 174343 56 397) (L 351316 132 124);
    Stage (L 174340 13 291) (L 174341 56 365) (L 351317 130 35);
    Stage (L 174338 13 259) (L 174339 56 333) (L 351318 125 212);
    Stage (L 174336 13 227) (L 174337 56 301) (L 351319 122 666);
    Stage (L 174334 13 195) (L 174335 56 269) (L 351320 120 103);
    Stage (L 174331 13 163) (L 174332 56 237) (L 351321 116 379)] (L 174330 110 495);
  Plan 18 (L 234173 847 851) (L 351078 116 415) [
    Stage (L 174374 13 388) (L 174375 57 20) (L 350856 156 464);
    Stage (L 174371 13 356) (L 174372 56 430) (L 350857 133 751);
    Stage (L 174369 13 324) (L 174370 56 398) (L 350858 132 123);
    Stage (L 174367 13 292) (L 174368 56 366) (L 350859 130 34);
    Stage (L 174365 13 260) (L 174366 56 334) (L 350860 125 211);
    Stage (L 174363 13 228) (L 174364 56 302) (L 350861 122 665);
    Stage (L 174361 13 196) (L 174362 56 270) (L 350862 120 102);
    Stage (L 174358 13 164) (L 174360 56 238) (L 350863 116 378)] (L 174357 110 496);
  Plan 19 (L 234174 847 852) (L 350614 116 416) [
    Stage (L 174400 13 389) (L 174401 57 21) (L 350403 156 463);
    Stage (L 174397 13 357) (L 174398 56 431) (L 350404 133 750);
    Stage (L 174395 13 325) (L 174396 56 399) (L 350405 132 122);
    Stage (L 174393 13 293) (L 174394 56 367) (L 350406 130 33);
    Stage (L 174391 13 261) (L 174392 56 335) (L 350408 125 210);
    Stage (L 174389 13 229) (L 174390 56 303) (L 350409 122 664);
    Stage (L 174387 13 197) (L 174388 56 271) (L 350410 120 101);
    Stage (L 174385 13 165) (L 174386 56 239) (L 350411 116 377)] (L 174383 110 497);
  Plan 20 (L 234176 847 854) (L 350169 116 417) [
    Stage (L 174426 13 390) (L 174427 57 22) (L 349959 156 462);
    Stage (L 174423 13 358) (L 174425 56 432) (L 349960 133 749);
    Stage (L 174421 13 326) (L 174422 56 400) (L 349961 132 121);
    Stage (L 174419 13 294) (L 174420 56 368) (L 349963 130 32);
    Stage (L 174417 13 262) (L 174418 56 336) (L 349964 125 209);
    Stage (L 174415 13 230) (L 174416 56 304) (L 349965 122 663);
    Stage (L 174413 13 198) (L 174414 56 272) (L 349966 120 100);
    Stage (L 174411 13 166) (L 174412 56 240) (L 349967 116 376)] (L 174409 110 498)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay4.
