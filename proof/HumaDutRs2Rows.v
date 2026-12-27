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
From Huma Require Import HumaDutReadZero HumaDutRs2Bank.
Module Rs2Rows.
Import ReadZero Rs2Bank.
Definition rows := [
  Entry (L 207799 109%nat 909%nat) (L 207801 821%nat 606%nat) (L 207379 821%nat 494%nat)
        (L 102120 821%nat 716%nat) (L 215210 346%nat 531%nat) (L 215215 826%nat 229%nat);
  Entry (L 207778 109%nat 908%nat) (L 207783 821%nat 605%nat) (L 207376 821%nat 493%nat)
        (L 102119 821%nat 715%nat) (L 215019 346%nat 530%nat) (L 215030 826%nat 155%nat);
  Entry (L 207770 109%nat 907%nat) (L 207776 821%nat 604%nat) (L 207361 821%nat 492%nat)
        (L 102117 821%nat 714%nat) (L 215004 346%nat 529%nat) (L 215011 825%nat 970%nat);
  Entry (L 207754 109%nat 906%nat) (L 207755 821%nat 603%nat) (L 207356 821%nat 491%nat)
        (L 102114 821%nat 713%nat) (L 214989 346%nat 528%nat) (L 214994 825%nat 768%nat);
  Entry (L 207738 109%nat 905%nat) (L 207749 821%nat 602%nat) (L 207345 821%nat 490%nat)
        (L 102107 821%nat 712%nat) (L 214970 346%nat 527%nat) (L 214974 825%nat 693%nat);
  Entry (L 207730 109%nat 904%nat) (L 207731 821%nat 601%nat) (L 207334 821%nat 489%nat)
        (L 102091 821%nat 711%nat) (L 214953 346%nat 526%nat) (L 214959 825%nat 618%nat);
  Entry (L 207712 109%nat 903%nat) (L 207717 821%nat 600%nat) (L 207332 821%nat 488%nat)
        (L 102085 821%nat 710%nat) (L 214933 346%nat 525%nat) (L 214938 825%nat 543%nat);
  Entry (L 207705 109%nat 902%nat) (L 207707 821%nat 599%nat) (L 207316 821%nat 487%nat)
        (L 102077 821%nat 709%nat) (L 214918 346%nat 524%nat) (L 214923 825%nat 467%nat);
  Entry (L 207684 109%nat 901%nat) (L 207689 821%nat 598%nat) (L 207311 821%nat 486%nat)
        (L 102064 821%nat 708%nat) (L 214897 346%nat 523%nat) (L 214908 825%nat 391%nat);
  Entry (L 207674 109%nat 900%nat) (L 207682 821%nat 597%nat) (L 207304 821%nat 485%nat)
        (L 102059 821%nat 707%nat) (L 214881 346%nat 522%nat) (L 214889 825%nat 315%nat);
  Entry (L 207660 109%nat 899%nat) (L 207661 821%nat 596%nat) (L 207289 821%nat 484%nat)
        (L 102058 821%nat 706%nat) (L 214866 346%nat 521%nat) (L 214871 825%nat 170%nat);
  Entry (L 207643 109%nat 898%nat) (L 207653 821%nat 595%nat) (L 207287 821%nat 483%nat)
        (L 102057 821%nat 705%nat) (L 214847 346%nat 520%nat) (L 214851 825%nat 26%nat);
  Entry (L 207635 109%nat 897%nat) (L 207637 821%nat 594%nat) (L 207273 821%nat 482%nat)
        (L 102048 821%nat 704%nat) (L 214830 346%nat 519%nat) (L 214836 824%nat 883%nat);
  Entry (L 207616 109%nat 896%nat) (L 207621 821%nat 593%nat) (L 207266 821%nat 481%nat)
        (L 102035 821%nat 703%nat) (L 214809 346%nat 518%nat) (L 214814 824%nat 739%nat);
  Entry (L 207610 109%nat 895%nat) (L 207613 821%nat 592%nat) (L 207263 821%nat 480%nat)
        (L 102025 821%nat 702%nat) (L 214794 346%nat 517%nat) (L 214799 824%nat 594%nat);
  Entry (L 207590 109%nat 894%nat) (L 207595 821%nat 591%nat) (L 207248 821%nat 479%nat)
        (L 102023 821%nat 701%nat) (L 214773 346%nat 516%nat) (L 214784 824%nat 449%nat);
  Entry (L 207578 109%nat 893%nat) (L 207588 821%nat 590%nat) (L 207243 821%nat 478%nat)
        (L 102007 821%nat 700%nat) (L 214758 346%nat 515%nat) (L 214765 824%nat 304%nat);
  Entry (L 207566 109%nat 892%nat) (L 207567 821%nat 589%nat) (L 207232 821%nat 477%nat)
        (L 102000 821%nat 699%nat) (L 214743 346%nat 514%nat) (L 214748 824%nat 159%nat);
  Entry (L 207548 109%nat 891%nat) (L 207557 821%nat 588%nat) (L 207221 821%nat 476%nat)
        (L 101999 821%nat 698%nat) (L 214724 346%nat 513%nat) (L 214728 824%nat 14%nat);
  Entry (L 207541 109%nat 890%nat) (L 207543 821%nat 587%nat) (L 207219 821%nat 475%nat)
        (L 101998 821%nat 697%nat) (L 214707 346%nat 512%nat) (L 214713 823%nat 870%nat);
  Entry (L 207520 109%nat 889%nat) (L 207526 821%nat 586%nat) (L 207203 821%nat 474%nat)
        (L 101992 821%nat 696%nat) (L 214687 346%nat 511%nat) (L 214692 823%nat 694%nat);
  Entry (L 207514 109%nat 888%nat) (L 207518 821%nat 585%nat) (L 207198 821%nat 473%nat)
        (L 101982 821%nat 695%nat) (L 214672 346%nat 510%nat) (L 214677 823%nat 518%nat);
  Entry (L 207496 109%nat 887%nat) (L 207499 821%nat 584%nat) (L 207191 821%nat 472%nat)
        (L 101970 821%nat 694%nat) (L 214651 346%nat 509%nat) (L 214662 823%nat 342%nat);
  Entry (L 207482 109%nat 886%nat) (L 207493 821%nat 583%nat) (L 207176 821%nat 471%nat)
        (L 101966 821%nat 693%nat) (L 214635 346%nat 508%nat) (L 214642 823%nat 166%nat);
  Entry (L 207472 109%nat 885%nat) (L 207473 821%nat 582%nat) (L 207174 821%nat 470%nat)
        (L 101955 821%nat 692%nat) (L 214620 346%nat 507%nat) (L 214625 822%nat 1033%nat);
  Entry (L 207454 109%nat 884%nat) (L 207461 821%nat 581%nat) (L 207160 821%nat 469%nat)
        (L 101943 821%nat 691%nat) (L 214601 346%nat 506%nat) (L 214605 822%nat 857%nat);
  Entry (L 207447 109%nat 883%nat) (L 207449 821%nat 580%nat) (L 207153 821%nat 468%nat)
        (L 101941 821%nat 690%nat) (L 214583 346%nat 505%nat) (L 214589 822%nat 681%nat);
  Entry (L 207426 109%nat 882%nat) (L 207431 821%nat 579%nat) (L 207150 821%nat 467%nat)
        (L 101940 821%nat 689%nat) (L 214563 346%nat 504%nat) (L 214568 822%nat 377%nat);
  Entry (L 207418 109%nat 881%nat) (L 207424 821%nat 578%nat) (L 207135 821%nat 466%nat)
        (L 101938 821%nat 688%nat) (L 214548 346%nat 503%nat) (L 214553 822%nat 5%nat);
  Entry (L 207402 109%nat 880%nat) (L 207403 821%nat 577%nat) (L 207130 821%nat 465%nat)
        (L 101931 821%nat 687%nat) (L 214527 346%nat 502%nat) (L 214538 821%nat 906%nat);
  Entry (L 207386 109%nat 879%nat) (L 207397 821%nat 576%nat) (L 207119 821%nat 464%nat)
        (L 101914 821%nat 686%nat) (L 214512 346%nat 501%nat) (L 214519 821%nat 796%nat)].
Lemma checked : Rs2Bank.chain rows.
Proof. vm_compute; repeat constructor;discriminate. Qed.
Theorem read d st a x :
  observed d st -> DutTrace.signal st 104682 5 a ->
  DutTrace.signal st 214502 5 a -> DutTrace.signal st 100689 1 1 ->
  DutTrace.signal st 104732 32 x -> (a=0 -> x=0) ->
  Bus.word st 215215 = x.
Proof.
  intros H A B U X Z.
  pose proof (Rs2Bank.inject d st H a x (proj1 A)
    (read_at _ _ H 104682 5 105 118 _ ltac:(vm_compute;auto) A)
    (read_at _ _ H 214502 5 343 487 _ ltac:(vm_compute;auto) B)
    (read_at _ _ H 100689 1 343 486 _ ltac:(vm_compute;auto) U)
    (conj (proj1 X) (read_at _ _ H 104732 32 168 75 _ ltac:(vm_compute;auto) X))
    Z _ checked) as R.
  change (Select.good d st 32 (node 215215) (if a <=? 31 then x else 0)) in R.
  rewrite (proj2 (Z.leb_le a 31) ltac:(pose proof (proj1 A);lia)) in R.
  unfold Bus.word. rewrite (WbBase.observed_pin d st 215215 32 x (proj2 R)). reflexivity.
Qed.
End Rs2Rows.
