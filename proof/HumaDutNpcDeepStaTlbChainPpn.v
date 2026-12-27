From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutNpcDeepStaTlbPath HumaDutPtwNextDChain.
Module NpcDeepStaTlbChainPpn.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve.
Definition tail0:=
(Mux (w 288663 581 40) 121 (full (w 90523 565 125) 1) (Free (w 370980 3 1808)) (Live (Wire 121 (full (w 288662 577 643) 121)))
 Stop (Mux (w 288662 577 643) 121 (ReadZero.t (w 288715 541 564) 60 58) (Live (Wire 121 (full (w 288660 575 316) 121))) (Free (w 370979 3 1807))
 (Mux (w 288660 575 316) 121 (full (w 90067 309 72) 1) (Live (Wire 121 (full (w 288659 573 443) 121))) (Free (w 370978 3 1806))
 (Mux (w 288659 573 443) 121 (full (w 90524 541 335) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 288649 571 159) 61)))) (Live (Cat (Wire 60 (full (w 288715 541 564) 60)) (Cat (Cat (Cat (Wire 1 (full (w 90061 130 1129) 1)) (Wire 1 (ReadZero.t (w 271555 874 303) 8 5))) (Cat (Wire 9 (ReadZero.t (w 236235 849 263) 32 22)) (Wire 1 (full (w 271553 874 301) 1)))) (Cat (Cat (Wire 20 (full (w 236237 849 265) 20)) (Wire 1 (full (w 271553 874 301) 1))) (Cat (Wire 20 (full (w 271552 874 300) 20)) (Wire 8 (full (w 271555 874 303) 8)))))))
 (Mux (w 288649 571 159) 61 (full (w 90523 565 125) 1) (Free (w 370970 3 1798)) (Live (Wire 61 (full (w 288648 568 741) 61)))
 Stop (Mux (w 288648 568 741) 61 (ReadZero.t (w 288715 541 564) 60 58) (Live (Wire 61 (full (w 288646 566 33) 61))) (Free (w 370969 3 1797))
 (Mux (w 288646 566 33) 61 (full (w 90067 309 72) 1) (Live (Wire 61 (full (w 288645 554 151) 61))) (Free (w 370967 3 1795))
 (Mux (w 288645 554 151) 61 (full (w 90524 541 335) 1) (Live (Wire 61 (full (w 288644 541 562) 61))) (Free (w 370966 3 1794))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail1:=
(Mux (w 287369 774 55) 121 (full (w 91070 761 76) 1) (Free (w 370365 3 1193)) (Live (Wire 121 (full (w 287368 767 894) 121)))
 Stop (Mux (w 287368 767 894) 121 (ReadZero.t (w 287416 750 58) 60 58) (Live (Wire 121 (full (w 287367 766 610) 121))) (Free (w 370364 3 1192))
 (Mux (w 287367 766 610) 121 (ReadZero.t (w 288483 744 538) 122 0) (Live (Wire 121 (full (w 287366 766 15) 121))) (Free (w 370363 3 1191))
 (Mux (w 287366 766 15) 121 (full (w 91071 541 696) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 287357 765 209) 61)))) (Live (Cat (Wire 60 (full (w 287416 750 58) 60)) (Wire 61 (ReadZero.t (w 288483 744 538) 122 1))))
 (Mux (w 287357 765 209) 61 (full (w 91070 761 76) 1) (Free (w 370356 3 1184)) (Live (Wire 61 (full (w 287356 763 310) 61)))
 Stop (Mux (w 287356 763 310) 61 (ReadZero.t (w 287416 750 58) 60 58) (Live (Wire 61 (full (w 287355 761 77) 61))) (Free (w 370355 3 1183))
 (Mux (w 287355 761 77) 61 (ReadZero.t (w 288483 744 538) 122 0) (Live (Wire 61 (full (w 287354 754 171) 61))) (Free (w 370354 3 1182))
 (Mux (w 287354 754 171) 61 (full (w 91071 541 696) 1) (Live (Wire 61 (full (w 287353 750 54) 61))) (Free (w 370353 3 1181))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail2:=
(Mux (w 286815 786 116) 121 (full (w 91615 784 239) 1) (Free (w 370091 3 919)) (Live (Wire 121 (full (w 286814 786 93) 121)))
 Stop (Mux (w 286814 786 93) 121 (ReadZero.t (w 286865 783 213) 60 58) (Live (Wire 121 (full (w 286813 786 67) 121))) (Free (w 370090 3 918))
 (Mux (w 286813 786 67) 121 (ReadZero.t (w 287192 783 32) 122 0) (Live (Wire 121 (full (w 286812 786 39) 121))) (Free (w 370089 3 917))
 (Mux (w 286812 786 39) 121 (full (w 91616 542 279) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 286801 786 14) 61)))) (Live (Cat (Wire 60 (full (w 286865 783 213) 60)) (Wire 61 (ReadZero.t (w 287192 783 32) 122 1))))
 (Mux (w 286801 786 14) 61 (full (w 91615 784 239) 1) (Free (w 370081 3 909)) (Live (Wire 61 (full (w 286800 784 296) 61)))
 Stop (Mux (w 286800 784 296) 61 (ReadZero.t (w 286865 783 213) 60 58) (Live (Wire 61 (full (w 286799 784 240) 61))) (Free (w 370080 3 908))
 (Mux (w 286799 784 240) 61 (ReadZero.t (w 287192 783 32) 122 0) (Live (Wire 61 (full (w 286798 784 55) 61))) (Free (w 370079 3 907))
 (Mux (w 286798 784 55) 61 (full (w 91616 542 279) 1) (Live (Wire 61 (full (w 286797 783 209) 61))) (Free (w 370078 3 906))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail3:=
(Mux (w 286189 787 854) 121 (full (w 92143 787 490) 1) (Free (w 369780 3 608)) (Live (Wire 121 (full (w 286188 787 810) 121)))
 Stop (Mux (w 286188 787 810) 121 (ReadZero.t (w 286237 787 274) 60 58) (Live (Wire 121 (full (w 286187 787 784) 121))) (Free (w 369779 3 607))
 (Mux (w 286187 787 784) 121 (ReadZero.t (w 286634 787 198) 122 0) (Live (Wire 121 (full (w 286185 787 755) 121))) (Free (w 369778 3 606))
 (Mux (w 286185 787 755) 121 (full (w 92144 542 638) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 286176 787 690) 61)))) (Live (Cat (Wire 60 (full (w 286237 787 274) 60)) (Wire 61 (ReadZero.t (w 286634 787 198) 122 1))))
 (Mux (w 286176 787 690) 61 (full (w 92143 787 490) 1) (Free (w 369771 3 599)) (Live (Wire 61 (full (w 286175 787 603) 61)))
 Stop (Mux (w 286175 787 603) 61 (ReadZero.t (w 286237 787 274) 60 58) (Live (Wire 61 (full (w 286174 787 491) 61))) (Free (w 369770 3 598))
 (Mux (w 286174 787 491) 61 (ReadZero.t (w 286634 787 198) 122 0) (Live (Wire 61 (full (w 286172 787 375) 61))) (Free (w 369769 3 597))
 (Mux (w 286172 787 375) 61 (full (w 92144 542 638) 1) (Live (Wire 61 (full (w 286171 787 270) 61))) (Free (w 369768 3 596))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail4:=
(Mux (w 285604 797 184) 121 (full (w 92685 794 865) 1) (Free (w 369525 3 353)) (Live (Wire 121 (full (w 285602 796 623) 121)))
 Stop (Mux (w 285602 796 623) 121 (ReadZero.t (w 285654 794 793) 60 58) (Live (Wire 121 (full (w 285601 796 216) 121))) (Free (w 369524 3 352))
 (Mux (w 285601 796 216) 121 (ReadZero.t (w 286013 794 742) 122 0) (Live (Wire 121 (full (w 285600 795 472) 121))) (Free (w 369523 3 351))
 (Mux (w 285600 795 472) 121 (full (w 92686 512 374) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 285589 795 192) 61)))) (Live (Cat (Wire 60 (full (w 285654 794 793) 60)) (Wire 61 (ReadZero.t (w 286013 794 742) 122 1))))
 (Mux (w 285589 795 192) 61 (full (w 92685 794 865) 1) (Free (w 369516 3 344)) (Live (Wire 61 (full (w 285588 795 39) 61)))
 Stop (Mux (w 285588 795 39) 61 (ReadZero.t (w 285654 794 793) 60 58) (Live (Wire 61 (full (w 285587 794 866) 61))) (Free (w 369515 3 343))
 (Mux (w 285587 794 866) 61 (ReadZero.t (w 286013 794 742) 122 0) (Live (Wire 61 (full (w 285586 794 816) 61))) (Free (w 369514 3 342))
 (Mux (w 285586 794 816) 61 (full (w 92686 512 374) 1) (Live (Wire 61 (full (w 285585 794 789) 61))) (Free (w 369513 3 341))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail5:=
(Mux (w 285074 803 275) 121 (full (w 93226 801 628) 1) (Free (w 369260 3 88)) (Live (Wire 121 (full (w 285073 803 35) 121)))
 Stop (Mux (w 285073 803 35) 121 (ReadZero.t (w 285122 801 433) 60 58) (Live (Wire 121 (full (w 285071 802 413) 121))) (Free (w 369259 3 87))
 (Mux (w 285071 802 413) 121 (ReadZero.t (w 285424 801 383) 122 0) (Live (Wire 121 (full (w 285070 802 381) 121))) (Free (w 369258 3 86))
 (Mux (w 285070 802 381) 121 (full (w 93227 512 665) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 285060 802 357) 61)))) (Live (Cat (Wire 60 (full (w 285122 801 433) 60)) (Wire 61 (ReadZero.t (w 285424 801 383) 122 1))))
 (Mux (w 285060 802 357) 61 (full (w 93226 801 628) 1) (Free (w 369251 3 79)) (Live (Wire 61 (full (w 285059 802 73) 61)))
 Stop (Mux (w 285059 802 73) 61 (ReadZero.t (w 285122 801 433) 60 58) (Live (Wire 61 (full (w 285058 801 629) 61))) (Free (w 369250 3 78))
 (Mux (w 285058 801 629) 61 (ReadZero.t (w 285424 801 383) 122 0) (Live (Wire 61 (full (w 285057 801 454) 61))) (Free (w 369249 3 77))
 (Mux (w 285057 801 454) 61 (full (w 93227 512 665) 1) (Live (Wire 61 (full (w 285056 801 429) 61))) (Free (w 369248 3 76))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).
Definition tail6:=
(Mux (w 284547 806 818) 121 (full (w 93952 805 582) 1) (Free (w 368990 2 2117)) (Live (Wire 121 (full (w 284546 806 709) 121)))
 Stop (Mux (w 284546 806 709) 121 (ReadZero.t (w 284593 805 192) 60 58) (Live (Wire 121 (full (w 284545 806 683) 121))) (Free (w 368989 2 2116))
 (Mux (w 284545 806 683) 121 (ReadZero.t (w 284900 805 139) 122 0) (Live (Wire 121 (full (w 284544 806 653) 121))) (Free (w 368988 2 2115))
 (Mux (w 284544 806 653) 121 (full (w 93953 513 1) 1) (Live (Cat (Zero 60) (Wire 61 (full (w 284535 806 567) 61)))) (Live (Cat (Wire 60 (full (w 284593 805 192) 60)) (Wire 61 (ReadZero.t (w 284900 805 139) 122 1))))
 (Mux (w 284535 806 567) 61 (full (w 93952 805 582) 1) (Free (w 368981 2 2108)) (Live (Wire 61 (full (w 284534 806 219) 61)))
 Stop (Mux (w 284534 806 219) 61 (ReadZero.t (w 284593 805 192) 60 58) (Live (Wire 61 (full (w 284533 805 583) 61))) (Free (w 368980 2 2107))
 (Mux (w 284533 805 583) 61 (ReadZero.t (w 284900 805 139) 122 0) (Live (Wire 61 (full (w 284532 805 279) 61))) (Free (w 368979 2 2106))
 (Mux (w 284532 805 279) 61 (full (w 93953 513 1) 1) (Live (Wire 61 (full (w 284531 805 188) 61))) (Free (w 368978 2 2105))
 Stop Stop) Stop) Stop)) Stop) Stop) Stop)).

Record relay:=Relay {prior:Z;merge:Z;stop_at:Z;extra:path;body:stage}.
Definition rows:=[
Relay 0 288674 288644 tail0 stage0;
Relay 288483 287379 287353 tail1 stage1;
Relay 287192 286826 286797 tail2 stage2;
Relay 286634 286200 286171 tail3 stage3;
Relay 286013 285617 285585 tail4 stage4;
Relay 285424 285085 285056 tail5 stage5;
Relay 284900 284559 284531 tail6 stage6].
Fixpoint extended z y t:=match t with
 | Stop=>Stop
 | Mux o w g l r a b=>Mux o w g l r (if id o=?z then y else extended z y a) (extended z y b)
 end.
Definition ppn j:point:=if j=?28 then (271553,0) else (271552,j-8).
Definition targets x j:=[ppn j;(stop_at x,j)]++(if prior x=?0 then [] else [(prior x,j+1)]).
Definition run f g x h:=let j:=Z.of_nat h in
 NpcDeepStaTlbPath.check (targets x j) f g (extended (merge x) (extra x) (pack0(body x))) []
  (Some(fst(dest(body x)),j+1)).
Definition pages:=map Z.to_nat [66;130;306;309;316;512;513;514;515;516;520;541;542;552;554;555;557;560;565;566;568;569;571;573;575;577;580;581;585;618;619;620;621;622;624;640;641;642;643;648;649;651;743;744;750;754;761;763;765;766;767;774;775;777;778;779;780;781;782;783;784;786;787;788;789;791;792;793;794;795;796;797;798;799;800;801;802;803;804;805;806;807;849;874].
Definition verify f g x:=forallb (run f g x) (seq 8 21).
Lemma all:forallb (verify (cache cells pages) (cache inputs [2;3]%nat)) rows=true.
Proof. vm_compute;reflexivity. Qed.
End NpcDeepStaTlbChainPpn.
