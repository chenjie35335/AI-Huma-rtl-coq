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

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDChoice
 HumaDutExMulCapture.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice ExMulCapture.

From Huma Require Import HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbLane.
Import NpcDeepLoadTlbPack.

From Huma Require Import HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbPass HumaDutNpcDeepLoadTlbAlive.
Module NpcDeepLoadTlbWalkPort.
Import NpcDeepLoadTlbWalk NpcDeepLoadTlbPass.
Definition path0:=[
  Step (l 288639 575 317) (direct (l 90536 124 177) 1) false (Live (Zero 32));
  Step (l 288640 577 644) (direct (l 90524 541 335) 1) true (Free (l 370962 3 1790));
  Step (l 288641 581 41) (direct (l 90067 309 72) 1) true (Free (l 370963 3 1791));
  Step (l 288642 585 211) (t (l 288715 541 564) 60 58) true (Free (l 370964 3 1792));
  Step (l 288643 618 78) (direct (l 90523 565 125) 1) false (Free (l 370965 3 1793));
  Step (l 288650 619 407) (direct (l 90524 541 335) 1) true (Live (Zero 32));
  Step (l 288651 621 3) (direct (l 90067 309 72) 1) true (Free (l 370971 3 1799));
  Step (l 288652 622 10) (t (l 288715 541 564) 60 58) true (Free (l 370972 3 1800));
  Step (l 288653 624 298) (direct (l 90523 565 125) 1) false (Free (l 370973 3 1801));
  Step (l 288664 640 223) (direct (l 90067 309 72) 1) true (Live (Zero 32));
  Step (l 288665 641 679) (t (l 288715 541 564) 60 58) true (Free (l 370981 3 1809));
  Step (l 288667 642 899) (direct (l 90523 565 125) 1) false (Free (l 370983 3 1811));
  Step (l 288697 643 818) (t (l 288715 541 564) 60 58) true (Live (Zero 32));
  Step (l 288698 648 149) (direct (l 90523 565 125) 1) false (Free (l 371004 3 1832));
  Step (l 288710 649 226) (direct (l 90523 565 125) 1) false (Live (Zero 32));
  Step (l 288464 649 827) (direct (l 90607 552 70) 1) true (Live (Zero 32));
  Step (l 288465 651 4) (direct (l 90573 577 510) 1) false (Free (l 370828 3 1656));
  Step (l 288466 743 266) (direct (l 90572 568 580) 1) false (Free (l 370829 3 1657));
  Step (l 288467 744 539) (direct (l 90571 565 128) 1) false (Free (l 370830 3 1658))].
Definition path1:=[
  Step (l 287347 765 207) (direct (l 91083 124 178) 1) false (Live (Zero 32));
  Step (l 287348 766 13) (direct (l 91071 541 696) 1) true (Free (l 370348 3 1176));
  Step (l 287349 766 608) (t (l 288483 744 538) 122 0) true (Free (l 370349 3 1177));
  Step (l 287350 767 892) (t (l 287416 750 58) 60 58) true (Free (l 370350 3 1178));
  Step (l 287352 774 53) (direct (l 91070 761 76) 1) false (Free (l 370352 3 1180));
  Step (l 287358 775 745) (direct (l 91071 541 696) 1) true (Live (Zero 32));
  Step (l 287359 777 18) (t (l 288483 744 538) 122 0) true (Free (l 370357 3 1185));
  Step (l 287360 777 691) (t (l 287416 750 58) 60 58) true (Free (l 370358 3 1186));
  Step (l 287361 778 758) (direct (l 91070 761 76) 1) false (Free (l 370359 3 1187));
  Step (l 287370 779 276) (t (l 288483 744 538) 122 0) true (Live (Zero 32));
  Step (l 287371 779 756) (t (l 287416 750 58) 60 58) true (Free (l 370366 3 1194));
  Step (l 287372 780 69) (direct (l 91070 761 76) 1) false (Free (l 370367 3 1195));
  Step (l 287400 780 478) (t (l 287416 750 58) 60 58) true (Live (Zero 32));
  Step (l 287401 781 331) (direct (l 91070 761 76) 1) false (Free (l 370387 3 1215));
  Step (l 287411 781 737) (direct (l 91070 761 76) 1) false (Live (Zero 32));
  Step (l 287173 781 1032) (direct (l 91156 555 68) 1) true (Live (Zero 32));
  Step (l 287174 782 184) (direct (l 91121 766 605) 1) false (Free (l 370221 3 1049));
  Step (l 287175 782 464) (direct (l 91120 568 809) 1) false (Free (l 370222 3 1050));
  Step (l 287176 782 613) (direct (l 91119 566 103) 1) false (Free (l 370223 3 1051))].
Definition path2:=[
  Step (l 286792 786 12) (direct (l 91629 124 179) 1) false (Live (Zero 32));
  Step (l 286793 786 37) (direct (l 91616 542 279) 1) true (Free (l 370074 3 902));
  Step (l 286794 786 65) (t (l 287192 783 32) 122 0) true (Free (l 370075 3 903));
  Step (l 286795 786 91) (t (l 286865 783 213) 60 58) true (Free (l 370076 3 904));
  Step (l 286796 786 114) (direct (l 91615 784 239) 1) false (Free (l 370077 3 905));
  Step (l 286803 786 137) (direct (l 91616 542 279) 1) true (Live (Zero 32));
  Step (l 286804 786 157) (t (l 287192 783 32) 122 0) true (Free (l 370082 3 910));
  Step (l 286805 786 177) (t (l 286865 783 213) 60 58) true (Free (l 370083 3 911));
  Step (l 286806 786 203) (direct (l 91615 784 239) 1) false (Free (l 370084 3 912));
  Step (l 286816 786 224) (t (l 287192 783 32) 122 0) true (Live (Zero 32));
  Step (l 286817 786 260) (t (l 286865 783 213) 60 58) true (Free (l 370092 3 920));
  Step (l 286818 787 16) (direct (l 91615 784 239) 1) false (Free (l 370093 3 921));
  Step (l 286847 787 37) (t (l 286865 783 213) 60 58) true (Live (Zero 32));
  Step (l 286848 787 58) (direct (l 91615 784 239) 1) false (Free (l 370114 3 942));
  Step (l 286860 787 77) (direct (l 91615 784 239) 1) false (Live (Zero 32));
  Step (l 286615 787 96) (direct (l 91694 557 219) 1) true (Live (Zero 32));
  Step (l 286616 787 115) (direct (l 91662 786 62) 1) false (Free (l 369940 3 768));
  Step (l 286617 787 132) (direct (l 91661 569 34) 1) false (Free (l 369941 3 769));
  Step (l 286619 787 149) (direct (l 91660 566 517) 1) false (Free (l 369943 3 771))].
Definition path3:=[
  Step (l 286166 787 688) (direct (l 92157 124 180) 1) false (Live (Zero 32));
  Step (l 286167 787 753) (direct (l 92144 542 638) 1) true (Free (l 369764 3 592));
  Step (l 286168 787 782) (t (l 286634 787 198) 122 0) true (Free (l 369765 3 593));
  Step (l 286169 787 808) (t (l 286237 787 274) 60 58) true (Free (l 369766 3 594));
  Step (l 286170 787 852) (direct (l 92143 787 490) 1) false (Free (l 369767 3 595));
  Step (l 286177 787 897) (direct (l 92144 542 638) 1) true (Live (Zero 32));
  Step (l 286178 787 944) (t (l 286634 787 198) 122 0) true (Free (l 369772 3 600));
  Step (l 286179 788 45) (t (l 286237 787 274) 60 58) true (Free (l 369773 3 601));
  Step (l 286180 788 228) (direct (l 92143 787 490) 1) false (Free (l 369774 3 602));
  Step (l 286190 789 247) (t (l 286634 787 198) 122 0) true (Live (Zero 32));
  Step (l 286191 791 518) (t (l 286237 787 274) 60 58) true (Free (l 369781 3 609));
  Step (l 286192 792 498) (direct (l 92143 787 490) 1) false (Free (l 369782 3 610));
  Step (l 286220 792 1037) (t (l 286237 787 274) 60 58) true (Live (Zero 32));
  Step (l 286221 793 583) (direct (l 92143 787 490) 1) false (Free (l 369801 3 629));
  Step (l 286231 793 731) (direct (l 92143 787 490) 1) false (Live (Zero 32));
  Step (l 285995 793 943) (direct (l 92224 560 219) 1) true (Live (Zero 32));
  Step (l 285996 794 269) (direct (l 92191 787 773) 1) false (Free (l 369642 3 470));
  Step (l 285997 794 491) (direct (l 92190 569 233) 1) false (Free (l 369643 3 471));
  Step (l 285999 794 705) (direct (l 92189 566 931) 1) false (Free (l 369644 3 472))].
Definition path i:=if Nat.eqb i 0 then path0 else if Nat.eqb i 1 then path1 else if Nat.eqb i 2 then path2 else path3.
Definition pages:=map Z.to_nat [11;42;94;124;130;309;539;541;542;543;552;554;555;557;560;563;565;566;567;568;569;571;573;575;577;581;585;618;619;621;622;624;640;641;642;643;648;649;651;743;744;750;754;761;763;765;766;767;774;775;777;778;779;780;781;782;783;784;786;787;788;789;791;792;793;794;874].
Definition ins:=map Z.to_nat [2;3].

Definition fields i:=packed (source i) (cols i).
Definition tests f g i:=check f g (vars i) (path i) (fields i).
Lemma checked:forallb (tests (cache cells pages) (cache inputs ins)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma paired i:(i<4)%nat -> finish (path i) (fields i)=Wire 32 (direct (response i) 32).
Proof. destruct i as [|[|[|[|i]]]];intro I;try lia;reflexivity. Qed.
Theorem computed d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 walk_address st i=pa st (source i).
Proof.
 intros H U I V M K.
 pose proof (NpcDeepLoadTlbAlive.agree_walk _ _ _ H U I V M K) as G.
 pose proof (facts_ok _ _ _ H I V M K U G) as F.
 pose proof (NpcDeepLoadTlbPack.restore NpcDeepLoadTlbWalk.pages NpcDeepLoadTlbWalk.ins (source i) (guards i) (cols i)
   (proj1 (forallb_forall _ _) verify_all i ltac:(apply in_seq;lia))) as A.
 pose proof (valid_ok _ (proj1 (andb_prop _ _ A))) as B.
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J.
 unfold tests in J. rewrite NpcDeepLoadTlbPass.restore in J.
 pose proof (preserved _ _ (vars i) (path i) (fields i) H U F B eq_refl J) as D. rewrite (paired _ I) in D.
 exact (eq_trans D (exact_pa _ _ _ H U I G)).
Qed.
End NpcDeepLoadTlbWalkPort.
