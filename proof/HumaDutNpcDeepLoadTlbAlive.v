From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDChoice HumaDutExMulCapture.
Import ArbBus PtwDrobCheck PtwDChoice ExMulCapture.

From Huma Require Import HumaDutNpcDeepStaTlbChain.
Import NpcDeepStaTlbChain.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbDecision.
Module NpcDeepLoadTlbAlive.
Import NpcDeepLoadTlbDecision NpcDeepLoadTlbWalk.
Definition tree0:=(Mux (l 288351 787 822) 2 (direct (l 90571 565 128) 1) (Free (l 370745 3 1573)) (Live (Wire 2 (direct (l 288350 787 797) 2))) Stop 
 (Mux (l 288350 787 797) 2 (direct (l 90572 568 580) 1) (Free (l 370744 3 1572)) (Live (Wire 2 (direct (l 288349 787 768) 2))) Stop 
 (Mux (l 288349 787 768) 2 (direct (l 90573 577 510) 1) (Live (Wire 2 (direct (l 90574 787 744) 2))) (Live (Wire 2 (direct (l 288331 643 816) 2))) Stop 
 (Mux (l 288331 643 816) 2 (direct (l 90571 565 128) 1) (Free (l 370730 3 1558)) (Live (Wire 2 (direct (l 288329 642 897) 2))) Stop 
 (Mux (l 288329 642 897) 2 (direct (l 90572 568 580) 1) (Free (l 370728 3 1556)) (Live (Wire 2 (direct (l 288328 641 677) 2))) Stop 
 (Mux (l 288328 641 677) 2 (direct (l 90573 577 510) 1) (Free (l 370727 3 1555)) (Live (Wire 2 (direct (l 288327 640 221) 2))) Stop 
 (Mux (l 288327 640 221) 2 (direct (l 90607 552 70) 1) (Live (Wire 2 (direct (l 288711 624 296) 2))) (Live (Zero 2)) 
 (Mux (l 288711 624 296) 2 (direct (l 90523 565 125) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 288700 622 5) 2))) Stop 
 (Mux (l 288700 622 5) 2 (direct (l 90523 565 125) 1) (Free (l 371005 3 1833)) (Live (Wire 2 (direct (l 288699 620 831) 2))) Stop 
 (Mux (l 288699 620 831) 2 (t (l 288715 541 564) 60 58) (Live (Wire 2 (direct (l 288670 619 341) 2))) (Live (Zero 2)) 
 (Mux (l 288670 619 341) 2 (direct (l 90523 565 125) 1) (Free (l 370985 3 1813)) (Live (Wire 2 (direct (l 288669 618 12) 2))) Stop 
 (Mux (l 288669 618 12) 2 (t (l 288715 541 564) 60 58) (Live (Wire 2 (direct (l 288668 585 144) 2))) (Free (l 370984 3 1812)) 
 (Mux (l 288668 585 144) 2 (direct (l 90067 309 72) 1) (Live (Wire 2 (direct (l 288658 580 67) 2))) (Live (Zero 2)) 
 (Mux (l 288658 580 67) 2 (direct (l 90523 565 125) 1) (Free (l 370977 3 1805)) (Live (Wire 2 (direct (l 288657 577 513) 2))) Stop 
 (Mux (l 288657 577 513) 2 (t (l 288715 541 564) 60 58) (Live (Wire 2 (direct (l 288655 575 312) 2))) (Free (l 370976 3 1804)) 
 (Mux (l 288655 575 312) 2 (direct (l 90067 309 72) 1) (Live (Wire 2 (direct (l 288654 573 418) 2))) (Free (l 370974 3 1802)) 
 (Mux (l 288654 573 418) 2 (direct (l 90524 541 335) 1) (Live (Cat (Wire 1 (direct (l 288632 571 3) 1)) (Wire 1 (direct (l 288637 571 4) 1)))) (Live (Zero 2)) 
 (Mux (l 288637 571 4) 1 (direct (l 90523 565 125) 1) (Free (l 370961 3 1789)) (Live (Wire 1 (direct (l 288636 568 586) 1))) Stop 
 (Mux (l 288636 568 586) 1 (t (l 288715 541 564) 60 58) (Live (Wire 1 (direct (l 288635 565 127) 1))) (Free (l 370960 3 1788)) 
 (Mux (l 288635 565 127) 1 (direct (l 90067 309 72) 1) (Live (Wire 1 (direct (l 288634 552 69) 1))) (Free (l 370959 3 1787)) 
 (Mux (l 288634 552 69) 1 (direct (l 90524 541 335) 1) (Live (Wire 1 (direct (l 288633 129 699) 1))) (Free (l 370958 3 1786)) 
 (Mux (l 288633 129 699) 1 (direct (l 90536 124 177) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree1:=(Mux (l 287060 787 855) 2 (direct (l 91119 566 103) 1) (Free (l 370142 3 970)) (Live (Wire 2 (direct (l 287059 787 811) 2))) Stop 
 (Mux (l 287059 787 811) 2 (direct (l 91120 568 809) 1) (Free (l 370141 3 969)) (Live (Wire 2 (direct (l 287058 787 785) 2))) Stop 
 (Mux (l 287058 787 785) 2 (direct (l 91121 766 605) 1) (Live (Wire 2 (direct (l 91122 787 756) 2))) (Live (Wire 2 (direct (l 287039 781 329) 2))) Stop 
 (Mux (l 287039 781 329) 2 (direct (l 91119 566 103) 1) (Free (l 370128 3 956)) (Live (Wire 2 (direct (l 287038 780 476) 2))) Stop 
 (Mux (l 287038 780 476) 2 (direct (l 91120 568 809) 1) (Free (l 370127 3 955)) (Live (Wire 2 (direct (l 287037 780 67) 2))) Stop 
 (Mux (l 287037 780 67) 2 (direct (l 91121 766 605) 1) (Free (l 370126 3 954)) (Live (Wire 2 (direct (l 287036 779 754) 2))) Stop 
 (Mux (l 287036 779 754) 2 (direct (l 91156 555 68) 1) (Live (Wire 2 (direct (l 287412 779 274) 2))) (Live (Zero 2)) 
 (Mux (l 287412 779 274) 2 (direct (l 91070 761 76) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 287404 778 756) 2))) Stop 
 (Mux (l 287404 778 756) 2 (direct (l 91070 761 76) 1) (Free (l 370388 3 1216)) (Live (Wire 2 (direct (l 287402 777 689) 2))) Stop 
 (Mux (l 287402 777 689) 2 (t (l 287416 750 58) 60 58) (Live (Wire 2 (direct (l 287375 777 16) 2))) (Live (Zero 2)) 
 (Mux (l 287375 777 16) 2 (direct (l 91070 761 76) 1) (Free (l 370369 3 1197)) (Live (Wire 2 (direct (l 287374 775 743) 2))) Stop 
 (Mux (l 287374 775 743) 2 (t (l 287416 750 58) 60 58) (Live (Wire 2 (direct (l 287373 774 51) 2))) (Free (l 370368 3 1196)) 
 (Mux (l 287373 774 51) 2 (t (l 288483 744 538) 122 0) (Live (Wire 2 (direct (l 287365 767 890) 2))) (Live (Zero 2)) 
 (Mux (l 287365 767 890) 2 (direct (l 91070 761 76) 1) (Free (l 370362 3 1190)) (Live (Wire 2 (direct (l 287364 766 606) 2))) Stop 
 (Mux (l 287364 766 606) 2 (t (l 287416 750 58) 60 58) (Live (Wire 2 (direct (l 287363 766 11) 2))) (Free (l 370361 3 1189)) 
 (Mux (l 287363 766 11) 2 (t (l 288483 744 538) 122 0) (Live (Wire 2 (direct (l 287362 765 205) 2))) (Free (l 370360 3 1188)) 
 (Mux (l 287362 765 205) 2 (direct (l 91071 541 696) 1) (Live (Cat (Wire 1 (direct (l 287341 763 304) 1)) (Wire 1 (direct (l 287346 763 305) 1)))) (Live (Zero 2)) 
 (Mux (l 287346 763 305) 1 (direct (l 91070 761 76) 1) (Free (l 370347 3 1175)) (Live (Wire 1 (direct (l 287345 754 194) 1))) Stop 
 (Mux (l 287345 754 194) 1 (t (l 287416 750 58) 60 58) (Live (Wire 1 (direct (l 287344 750 53) 1))) (Free (l 370346 3 1174)) 
 (Mux (l 287344 750 53) 1 (t (l 288483 744 538) 122 0) (Live (Wire 1 (direct (l 287343 555 67) 1))) (Free (l 370345 3 1173)) 
 (Mux (l 287343 555 67) 1 (direct (l 91071 541 696) 1) (Live (Wire 1 (direct (l 287342 129 701) 1))) (Free (l 370344 3 1172)) 
 (Mux (l 287342 129 701) 1 (direct (l 91083 124 178) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree2:=(Mux (l 286501 787 857) 2 (direct (l 91660 566 517) 1) (Free (l 369861 3 689)) (Live (Wire 2 (direct (l 286500 787 813) 2))) Stop 
 (Mux (l 286500 787 813) 2 (direct (l 91661 569 34) 1) (Free (l 369860 3 688)) (Live (Wire 2 (direct (l 286499 787 787) 2))) Stop 
 (Mux (l 286499 787 787) 2 (direct (l 91662 786 62) 1) (Live (Wire 2 (direct (l 91663 787 758) 2))) (Live (Wire 2 (direct (l 286482 787 56) 2))) Stop 
 (Mux (l 286482 787 56) 2 (direct (l 91660 566 517) 1) (Free (l 369848 3 676)) (Live (Wire 2 (direct (l 286481 787 35) 2))) Stop 
 (Mux (l 286481 787 35) 2 (direct (l 91661 569 34) 1) (Free (l 369847 3 675)) (Live (Wire 2 (direct (l 286480 787 14) 2))) Stop 
 (Mux (l 286480 787 14) 2 (direct (l 91662 786 62) 1) (Free (l 369846 3 674)) (Live (Wire 2 (direct (l 286478 786 258) 2))) Stop 
 (Mux (l 286478 786 258) 2 (direct (l 91694 557 219) 1) (Live (Wire 2 (direct (l 286861 786 222) 2))) (Live (Zero 2)) 
 (Mux (l 286861 786 222) 2 (direct (l 91615 784 239) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 286852 786 201) 2))) Stop 
 (Mux (l 286852 786 201) 2 (direct (l 91615 784 239) 1) (Free (l 370115 3 943)) (Live (Wire 2 (direct (l 286851 786 175) 2))) Stop 
 (Mux (l 286851 786 175) 2 (t (l 286865 783 213) 60 58) (Live (Wire 2 (direct (l 286822 786 155) 2))) (Live (Zero 2)) 
 (Mux (l 286822 786 155) 2 (direct (l 91615 784 239) 1) (Free (l 370096 3 924)) (Live (Wire 2 (direct (l 286821 786 135) 2))) Stop 
 (Mux (l 286821 786 135) 2 (t (l 286865 783 213) 60 58) (Live (Wire 2 (direct (l 286819 786 112) 2))) (Free (l 370095 3 923)) 
 (Mux (l 286819 786 112) 2 (t (l 287192 783 32) 122 0) (Live (Wire 2 (direct (l 286810 786 89) 2))) (Live (Zero 2)) 
 (Mux (l 286810 786 89) 2 (direct (l 91615 784 239) 1) (Free (l 370087 3 915)) (Live (Wire 2 (direct (l 286809 786 63) 2))) Stop 
 (Mux (l 286809 786 63) 2 (t (l 286865 783 213) 60 58) (Live (Wire 2 (direct (l 286808 786 35) 2))) (Free (l 370086 3 914)) 
 (Mux (l 286808 786 35) 2 (t (l 287192 783 32) 122 0) (Live (Wire 2 (direct (l 286807 786 10) 2))) (Free (l 370085 3 913)) 
 (Mux (l 286807 786 10) 2 (direct (l 91616 542 279) 1) (Live (Cat (Wire 1 (direct (l 286786 784 290) 1)) (Wire 1 (direct (l 286791 784 291) 1)))) (Live (Zero 2)) 
 (Mux (l 286791 784 291) 1 (direct (l 91615 784 239) 1) (Free (l 370073 3 901)) (Live (Wire 1 (direct (l 286790 784 78) 1))) Stop 
 (Mux (l 286790 784 78) 1 (t (l 286865 783 213) 60 58) (Live (Wire 1 (direct (l 286789 783 208) 1))) (Free (l 370072 3 900)) 
 (Mux (l 286789 783 208) 1 (t (l 287192 783 32) 122 0) (Live (Wire 1 (direct (l 286788 557 218) 1))) (Free (l 370071 3 899)) 
 (Mux (l 286788 557 218) 1 (direct (l 91616 542 279) 1) (Live (Wire 1 (direct (l 286787 129 703) 1))) (Free (l 370070 3 898)) 
 (Mux (l 286787 129 703) 1 (direct (l 91629 124 179) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree3:=(Mux (l 285883 794 267) 2 (direct (l 92189 566 931) 1) (Free (l 369567 3 395)) (Live (Wire 2 (direct (l 285882 793 941) 2))) Stop 
 (Mux (l 285882 793 941) 2 (direct (l 92190 569 233) 1) (Free (l 369566 3 394)) (Live (Wire 2 (direct (l 285881 793 729) 2))) Stop 
 (Mux (l 285881 793 729) 2 (direct (l 92191 787 773) 1) (Live (Wire 2 (direct (l 92192 789 244) 2))) (Live (Wire 2 (direct (l 285863 793 581) 2))) Stop 
 (Mux (l 285863 793 581) 2 (direct (l 92189 566 931) 1) (Free (l 369554 3 382)) (Live (Wire 2 (direct (l 285862 792 1035) 2))) Stop 
 (Mux (l 285862 792 1035) 2 (direct (l 92190 569 233) 1) (Free (l 369553 3 381)) (Live (Wire 2 (direct (l 285861 792 496) 2))) Stop 
 (Mux (l 285861 792 496) 2 (direct (l 92191 787 773) 1) (Free (l 369552 3 380)) (Live (Wire 2 (direct (l 285860 791 516) 2))) Stop 
 (Mux (l 285860 791 516) 2 (direct (l 92224 560 219) 1) (Live (Wire 2 (direct (l 286232 789 245) 2))) (Live (Zero 2)) 
 (Mux (l 286232 789 245) 2 (direct (l 92143 787 490) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 286224 788 226) 2))) Stop 
 (Mux (l 286224 788 226) 2 (direct (l 92143 787 490) 1) (Free (l 369802 3 630)) (Live (Wire 2 (direct (l 286223 788 43) 2))) Stop 
 (Mux (l 286223 788 43) 2 (t (l 286237 787 274) 60 58) (Live (Wire 2 (direct (l 286195 787 942) 2))) (Live (Zero 2)) 
 (Mux (l 286195 787 942) 2 (direct (l 92143 787 490) 1) (Free (l 369784 3 612)) (Live (Wire 2 (direct (l 286194 787 895) 2))) Stop 
 (Mux (l 286194 787 895) 2 (t (l 286237 787 274) 60 58) (Live (Wire 2 (direct (l 286193 787 850) 2))) (Free (l 369783 3 611)) 
 (Mux (l 286193 787 850) 2 (t (l 286634 787 198) 122 0) (Live (Wire 2 (direct (l 286184 787 806) 2))) (Live (Zero 2)) 
 (Mux (l 286184 787 806) 2 (direct (l 92143 787 490) 1) (Free (l 369777 3 605)) (Live (Wire 2 (direct (l 286183 787 780) 2))) Stop 
 (Mux (l 286183 787 780) 2 (t (l 286237 787 274) 60 58) (Live (Wire 2 (direct (l 286182 787 751) 2))) (Free (l 369776 3 604)) 
 (Mux (l 286182 787 751) 2 (t (l 286634 787 198) 122 0) (Live (Wire 2 (direct (l 286181 787 686) 2))) (Free (l 369775 3 603)) 
 (Mux (l 286181 787 686) 2 (direct (l 92144 542 638) 1) (Live (Cat (Wire 1 (direct (l 286159 787 597) 1)) (Wire 1 (direct (l 286165 787 598) 1)))) (Live (Zero 2)) 
 (Mux (l 286165 787 598) 1 (direct (l 92143 787 490) 1) (Free (l 369763 3 591)) (Live (Wire 1 (direct (l 286164 787 398) 1))) Stop 
 (Mux (l 286164 787 398) 1 (t (l 286237 787 274) 60 58) (Live (Wire 1 (direct (l 286163 787 269) 1))) (Free (l 369762 3 590)) 
 (Mux (l 286163 787 269) 1 (t (l 286634 787 198) 122 0) (Live (Wire 1 (direct (l 286162 560 218) 1))) (Free (l 369761 3 589)) 
 (Mux (l 286162 560 218) 1 (direct (l 92144 542 638) 1) (Live (Wire 1 (direct (l 286161 129 705) 1))) (Free (l 369760 3 588)) 
 (Mux (l 286161 129 705) 1 (direct (l 92157 124 180) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree i:=if Nat.eqb i 0 then tree0 else if Nat.eqb i 1 then tree1 else if Nat.eqb i 2 then tree2 else tree3.
Definition pages:=map Z.to_nat [124;129;309;539;541;542;552;555;557;560;565;566;568;569;571;573;575;577;580;585;618;619;620;622;624;640;641;642;643;744;750;754;761;763;765;766;767;774;775;777;778;779;780;781;783;784;786;787;788;789;791;792;793;794].
Definition ins:=map Z.to_nat [2;3].

Definition verify f g i:=verified f g i (tree i).
Lemma pins:forallb (verify (cache cells pages) (cache inputs ins)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma agree_walk d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 agree st (guards i).
Proof.
 intros H U I V M K. exact (accept _ _ _ (tree i) pages ins H U I V M K
  (proj1 (forallb_forall _ _) pins i ltac:(apply in_seq;lia))).
Qed.
End NpcDeepLoadTlbAlive.
