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
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutArbIssue.
Module ExLoadPaths.
Definition channels := [
  Channel (L 95664 302 867) (L 95512 298 1091) (L 282684 247 394)
    (Line (L 282506 503 819) (L 282493 443 425) (L 282492 440 557) (L 367744 2 871) (direct (L 95681 502 935) 1) (direct (L 95696 436 907) 1))
    (Line (L 282509 502 934) (L 282500 440 556) (L 282499 436 906) (L 367748 2 875) (direct (L 95677 502 502) 7) (direct (L 95692 433 604) 7))
    (Line (L 282510 621 717) (L 282502 451 188) (L 282501 447 397) (L 367749 2 876) (direct (L 95675 620 627) 32) (direct (L 95690 443 424) 32))
    (Line (L 282508 502 506) (L 282498 436 910) (L 282497 433 609) (L 367747 2 874) (t (L 95686 501 765) 185 145) (t (L 95701 431 433) 166 5))
    (Line (L 282507 502 505) (L 282496 436 909) (L 282495 433 608) (L 367746 2 873) (t (L 95686 501 765) 185 178) (t (L 95701 431 433) 166 38));
  Channel (L 95621 302 866) (L 95510 298 1090) (L 282703 247 393)
    (Line (L 282530 503 862) (L 282519 443 427) (L 282518 440 561) (L 367753 2 880) (direct (L 95640 503 39) 1) (direct (L 95657 436 914) 1))
    (Line (L 282533 503 38) (L 282525 440 560) (L 282524 436 913) (L 367756 2 883) (direct (L 95636 502 517) 7) (direct (L 95652 433 612) 7))
    (Line (L 282534 621 716) (L 282527 451 189) (L 282526 447 398) (L 367757 2 884) (direct (L 95634 620 626) 32) (direct (L 95651 443 426) 32))
    (Line (L 282532 502 521) (L 282523 436 917) (L 282522 433 617) (L 367755 2 882) (t (L 95645 501 769) 185 145) (t (L 95662 431 434) 166 5))
    (Line (L 282531 502 520) (L 282521 436 916) (L 282520 433 616) (L 367754 2 881) (t (L 95645 501 769) 185 178) (t (L 95662 431 434) 166 38));
  Channel (L 95580 302 865) (L 95508 298 1089) (L 282720 247 392)
    (Line (L 282555 504 21) (L 282543 443 429) (L 282542 440 565) (L 367760 2 887) (direct (L 95598 503 178) 1) (direct (L 95614 436 921) 1))
    (Line (L 282559 503 177) (L 282550 440 564) (L 282549 436 920) (L 367763 2 890) (direct (L 95593 502 532) 7) (direct (L 95610 433 620) 7))
    (Line (L 282560 621 715) (L 282552 451 190) (L 282551 447 399) (L 367764 2 891) (direct (L 95592 620 625) 32) (direct (L 95608 443 428) 32))
    (Line (L 282558 502 536) (L 282547 436 924) (L 282546 433 625) (L 367762 2 889) (t (L 95603 501 773) 185 145) (t (L 95619 431 435) 166 5))
    (Line (L 282557 502 535) (L 282545 436 923) (L 282544 433 624) (L 367761 2 888) (t (L 95603 501 773) 185 178) (t (L 95619 431 435) 166 38));
  Channel (L 95536 302 864) (L 95506 298 1088) (L 282739 247 391)
    (Line (L 282582 504 193) (L 282570 443 431) (L 282569 440 569) (L 367769 2 896) (direct (L 95555 503 317) 1) (direct (L 95572 436 928) 1))
    (Line (L 282585 503 316) (L 282576 440 568) (L 282575 436 927) (L 367772 2 899) (direct (L 95551 502 547) 7) (direct (L 95568 433 628) 7))
    (Line (L 282586 621 714) (L 282578 451 191) (L 282577 447 400) (L 367773 2 900) (direct (L 95549 620 624) 32) (direct (L 95566 443 430) 32))
    (Line (L 282584 502 551) (L 282574 436 931) (L 282573 433 633) (L 367771 2 898) (t (L 95560 501 777) 185 145) (t (L 95578 431 436) 166 5))
    (Line (L 282583 502 550) (L 282572 436 930) (L 282571 433 632) (L 367770 2 897) (t (L 95560 501 777) 185 178) (t (L 95578 431 436) 166 38))].
Definition linked (l:ArbIssue.lane) c :=
  let p := pos (fst l) in let r := snd l in
  ArbKill.valid_in r = valid c /\ ArbKill.dest_en r = direct (out (en c)) 1 /\
  ArbKill.deps r = direct (out (deps c)) 32 /\
  ArbBus.field ArbVectors.tags ((17-p)*7) 7 = Some (Some (direct (out (tag c)) 7)) /\
  ArbBus.field ArbVectors.values ((17-p)*32) 32 = Some (Some (direct (out (data c)) 32)).
Lemma attached : Forall2 linked (firstn 4 ArbIssue.lanes) channels.
Proof. do 4 (apply Forall2_cons; [vm_compute;repeat constructor|]);constructor. Qed.
Lemma checks : Forall certified channels.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j -> Forall (result (fst (snapshots j))) channels.
Proof.
  intro L. destruct (frame _ _ _ _ L) as [d [H R]].
  rewrite Forall_forall. intros c C. exact (sampled _ _ H R c (proj1 (Forall_forall _ _) checks c C)).
Qed.
End ExLoadPaths.
