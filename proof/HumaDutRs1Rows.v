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
From Huma Require Import HumaDutRs1Bank HumaDutLoadCore.
Module Rs1Rows.
Import ReadZero Rs2Bank Rs1Bank.
Definition rows:=[
 Lane (Entry (L 207799 109%nat 909%nat) (L 207801 821%nat 606%nat) (L 207379 821%nat 494%nat) (L 102120 821%nat 716%nat) (L 215195 431%nat 487%nat) (L 215200 826%nat 228%nat)) (L 207107 109%nat 877%nat) (L 207108 190%nat 243%nat);
 Lane (Entry (L 207778 109%nat 908%nat) (L 207783 821%nat 605%nat) (L 207376 821%nat 493%nat) (L 102119 821%nat 715%nat) (L 210622 431%nat 486%nat) (L 210623 826%nat 154%nat)) (L 207089 109%nat 876%nat) (L 207098 190%nat 242%nat);
 Lane (Entry (L 207770 109%nat 907%nat) (L 207776 821%nat 604%nat) (L 207361 821%nat 492%nat) (L 102117 821%nat 714%nat) (L 210606 431%nat 485%nat) (L 210617 825%nat 969%nat)) (L 207082 109%nat 875%nat) (L 207084 190%nat 241%nat);
 Lane (Entry (L 207754 109%nat 906%nat) (L 207755 821%nat 603%nat) (L 207356 821%nat 491%nat) (L 102114 821%nat 713%nat) (L 210598 431%nat 484%nat) (L 210599 825%nat 767%nat)) (L 207061 109%nat 874%nat) (L 207067 190%nat 240%nat);
 Lane (Entry (L 207738 109%nat 905%nat) (L 207749 821%nat 602%nat) (L 207345 821%nat 490%nat) (L 102107 821%nat 712%nat) (L 210582 431%nat 483%nat) (L 210593 825%nat 692%nat)) (L 207055 109%nat 873%nat) (L 207059 190%nat 239%nat);
 Lane (Entry (L 207730 109%nat 904%nat) (L 207731 821%nat 601%nat) (L 207334 821%nat 489%nat) (L 102091 821%nat 711%nat) (L 210574 431%nat 482%nat) (L 210575 825%nat 617%nat)) (L 207037 109%nat 872%nat) (L 207040 190%nat 238%nat);
 Lane (Entry (L 207712 109%nat 903%nat) (L 207717 821%nat 600%nat) (L 207332 821%nat 488%nat) (L 102085 821%nat 710%nat) (L 210558 431%nat 481%nat) (L 210569 825%nat 542%nat)) (L 207021 109%nat 871%nat) (L 207032 190%nat 237%nat);
 Lane (Entry (L 207705 109%nat 902%nat) (L 207707 821%nat 599%nat) (L 207316 821%nat 487%nat) (L 102077 821%nat 709%nat) (L 210549 431%nat 480%nat) (L 210551 825%nat 466%nat)) (L 207012 109%nat 870%nat) (L 207014 190%nat 236%nat);
 Lane (Entry (L 207684 109%nat 901%nat) (L 207689 821%nat 598%nat) (L 207311 821%nat 486%nat) (L 102064 821%nat 708%nat) (L 210533 431%nat 479%nat) (L 210544 825%nat 390%nat)) (L 206993 109%nat 869%nat) (L 206998 190%nat 235%nat);
 Lane (Entry (L 207674 109%nat 900%nat) (L 207682 821%nat 597%nat) (L 207304 821%nat 485%nat) (L 102059 821%nat 707%nat) (L 210525 431%nat 478%nat) (L 210526 825%nat 314%nat)) (L 206985 109%nat 868%nat) (L 206989 190%nat 234%nat);
 Lane (Entry (L 207660 109%nat 899%nat) (L 207661 821%nat 596%nat) (L 207289 821%nat 484%nat) (L 102058 821%nat 706%nat) (L 210509 431%nat 477%nat) (L 210520 825%nat 169%nat)) (L 206967 109%nat 867%nat) (L 206970 190%nat 233%nat);
 Lane (Entry (L 207643 109%nat 898%nat) (L 207653 821%nat 595%nat) (L 207287 821%nat 483%nat) (L 102057 821%nat 705%nat) (L 210500 431%nat 476%nat) (L 210501 825%nat 25%nat)) (L 206951 109%nat 866%nat) (L 206962 190%nat 232%nat);
 Lane (Entry (L 207635 109%nat 897%nat) (L 207637 821%nat 594%nat) (L 207273 821%nat 482%nat) (L 102048 821%nat 704%nat) (L 210484 431%nat 475%nat) (L 210495 824%nat 882%nat)) (L 206942 109%nat 865%nat) (L 206944 190%nat 231%nat);
 Lane (Entry (L 207616 109%nat 896%nat) (L 207621 821%nat 593%nat) (L 207266 821%nat 481%nat) (L 102035 821%nat 703%nat) (L 210476 431%nat 474%nat) (L 210477 824%nat 738%nat)) (L 206923 109%nat 864%nat) (L 206928 190%nat 230%nat);
 Lane (Entry (L 207610 109%nat 895%nat) (L 207613 821%nat 592%nat) (L 207263 821%nat 480%nat) (L 102025 821%nat 702%nat) (L 210460 431%nat 473%nat) (L 210471 824%nat 593%nat)) (L 206915 109%nat 863%nat) (L 206919 190%nat 229%nat);
 Lane (Entry (L 207590 109%nat 894%nat) (L 207595 821%nat 591%nat) (L 207248 821%nat 479%nat) (L 102023 821%nat 701%nat) (L 210452 431%nat 472%nat) (L 210453 824%nat 448%nat)) (L 206897 109%nat 862%nat) (L 206900 190%nat 228%nat);
 Lane (Entry (L 207578 109%nat 893%nat) (L 207588 821%nat 590%nat) (L 207243 821%nat 478%nat) (L 102007 821%nat 700%nat) (L 210436 431%nat 471%nat) (L 210447 824%nat 303%nat)) (L 206881 109%nat 861%nat) (L 206892 190%nat 227%nat);
 Lane (Entry (L 207566 109%nat 892%nat) (L 207567 821%nat 589%nat) (L 207232 821%nat 477%nat) (L 102000 821%nat 699%nat) (L 210428 431%nat 470%nat) (L 210429 824%nat 158%nat)) (L 206872 109%nat 860%nat) (L 206874 190%nat 226%nat);
 Lane (Entry (L 207548 109%nat 891%nat) (L 207557 821%nat 588%nat) (L 207221 821%nat 476%nat) (L 101999 821%nat 698%nat) (L 210412 431%nat 469%nat) (L 210423 824%nat 13%nat)) (L 206853 109%nat 859%nat) (L 206858 190%nat 225%nat);
 Lane (Entry (L 207541 109%nat 890%nat) (L 207543 821%nat 587%nat) (L 207219 821%nat 475%nat) (L 101998 821%nat 697%nat) (L 210404 431%nat 468%nat) (L 210405 823%nat 869%nat)) (L 206845 109%nat 858%nat) (L 206849 190%nat 224%nat);
 Lane (Entry (L 207520 109%nat 889%nat) (L 207526 821%nat 586%nat) (L 207203 821%nat 474%nat) (L 101992 821%nat 696%nat) (L 210388 431%nat 467%nat) (L 210399 823%nat 693%nat)) (L 206827 109%nat 857%nat) (L 206830 190%nat 223%nat);
 Lane (Entry (L 207514 109%nat 888%nat) (L 207518 821%nat 585%nat) (L 207198 821%nat 473%nat) (L 101982 821%nat 695%nat) (L 210379 431%nat 466%nat) (L 210380 823%nat 517%nat)) (L 206811 109%nat 856%nat) (L 206822 190%nat 222%nat);
 Lane (Entry (L 207496 109%nat 887%nat) (L 207499 821%nat 584%nat) (L 207191 821%nat 472%nat) (L 101970 821%nat 694%nat) (L 210363 431%nat 465%nat) (L 210374 823%nat 341%nat)) (L 206802 109%nat 855%nat) (L 206804 190%nat 221%nat);
 Lane (Entry (L 207482 109%nat 886%nat) (L 207493 821%nat 583%nat) (L 207176 821%nat 471%nat) (L 101966 821%nat 693%nat) (L 210355 431%nat 464%nat) (L 210356 823%nat 165%nat)) (L 206783 109%nat 854%nat) (L 206788 190%nat 220%nat);
 Lane (Entry (L 207472 109%nat 885%nat) (L 207473 821%nat 582%nat) (L 207174 821%nat 470%nat) (L 101955 821%nat 692%nat) (L 210338 431%nat 463%nat) (L 210349 822%nat 1032%nat)) (L 206775 109%nat 853%nat) (L 206779 190%nat 219%nat);
 Lane (Entry (L 207454 109%nat 884%nat) (L 207461 821%nat 581%nat) (L 207160 821%nat 469%nat) (L 101943 821%nat 691%nat) (L 210330 431%nat 462%nat) (L 210331 822%nat 856%nat)) (L 206757 109%nat 852%nat) (L 206760 190%nat 218%nat);
 Lane (Entry (L 207447 109%nat 883%nat) (L 207449 821%nat 580%nat) (L 207153 821%nat 468%nat) (L 101941 821%nat 690%nat) (L 210314 431%nat 461%nat) (L 210325 822%nat 680%nat)) (L 206741 109%nat 851%nat) (L 206752 190%nat 217%nat);
 Lane (Entry (L 207426 109%nat 882%nat) (L 207431 821%nat 579%nat) (L 207150 821%nat 467%nat) (L 101940 821%nat 689%nat) (L 210306 431%nat 460%nat) (L 210307 822%nat 376%nat)) (L 206732 109%nat 850%nat) (L 206734 190%nat 216%nat);
 Lane (Entry (L 207418 109%nat 881%nat) (L 207424 821%nat 578%nat) (L 207135 821%nat 466%nat) (L 101938 821%nat 688%nat) (L 210290 431%nat 459%nat) (L 210301 822%nat 4%nat)) (L 206713 109%nat 849%nat) (L 206718 190%nat 215%nat);
 Lane (Entry (L 207402 109%nat 880%nat) (L 207403 821%nat 577%nat) (L 207130 821%nat 465%nat) (L 101931 821%nat 687%nat) (L 210282 431%nat 458%nat) (L 210283 821%nat 905%nat)) (L 206705 109%nat 848%nat) (L 206709 190%nat 214%nat);
 Lane (Entry (L 207386 109%nat 879%nat) (L 207397 821%nat 576%nat) (L 207119 821%nat 464%nat) (L 101914 821%nat 686%nat) (L 210266 431%nat 457%nat) (L 210277 821%nat 795%nat)) (L 206687 109%nat 847%nat) (L 206690 190%nat 213%nat)].
Lemma checked : Rs1Bank.chain rows.
Proof. vm_compute; repeat constructor;discriminate. Qed.
Theorem read d st a x b y :
 observed d st -> DutTrace.signal st 104672 5 a ->
 DutTrace.signal st 104682 5 b -> DutTrace.signal st 210259 5 a ->
 DutTrace.signal st 100671 1 1 ->
 DutTrace.signal st 104712 32 x -> DutTrace.signal st 104732 32 y ->
 (a=0 -> x=0) -> (a=b -> x=y) -> Bus.word st 215200=x.
Proof.
 intros H A B R U X Y Z S.
 pose proof (Rs1Bank.inject d st H a x b y _ (proj1 A) (proj1 B)
    (read_at _ _ H 104672 5 105 117 _ ltac:(vm_compute;auto) A)
    (read_at _ _ H 104682 5 105 118 _ ltac:(vm_compute;auto) B)
    (read_at _ _ H 210259 5 427 708 _ ltac:(vm_compute;auto) R)
    (read_at _ _ H 100671 1 821 385 _ ltac:(vm_compute;auto) U)
    (LoadLogic.tap_bit _ _ H 100689 343 486 ltac:(vm_compute;auto))
    (conj (proj1 X) (read_at _ _ H 104712 32 168 74 _ ltac:(vm_compute;auto) X))
    (conj (proj1 Y) (read_at _ _ H 104732 32 168 75 _ ltac:(vm_compute;auto) Y))
    Z S _ checked) as V.
 change (Select.good d st 32 (node 215200) (if a <=? 31 then x else 0)) in V.
 rewrite (proj2 (Z.leb_le a 31) ltac:(pose proof (proj1 A);lia)) in V.
 unfold Bus.word. rewrite (WbBase.observed_pin d st 215200 32 x (proj2 V)). reflexivity.
Qed.
End Rs1Rows.
