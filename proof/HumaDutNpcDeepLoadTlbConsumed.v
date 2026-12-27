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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDChoice HumaDutExMulCapture.
Import ArbBus PtwDrobCheck PtwDChoice ExMulCapture.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbWalk.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbPass HumaDutNpcDeepLoadTlbAlive.
Module NpcDeepLoadTlbConsumed.
Import NpcDeepLoadTlbPass NpcDeepLoadTlbWalk.
Definition flow0:=[
  Step (l 288671 316 26) (direct (l 90067 309 72) 1) true (Live (Zero 1));
  Step (l 288672 554 153) (t (l 288715 541 564) 60 58) true (Free (l 370986 3 1814));
  Step (l 288673 568 582) (direct (l 90523 565 125) 1) false (Free (l 370987 3 1815));
  Step (l 288701 571 1) (t (l 288715 541 564) 60 58) true (Live (Zero 1));
  Step (l 288702 573 416) (direct (l 90523 565 125) 1) false (Free (l 371006 3 1834));
  Step (l 288712 575 310) (direct (l 90523 565 125) 1) false (Live (Zero 1));
  Step (l 288332 577 511) (direct (l 90607 552 70) 1) true (Live (Zero 1));
  Step (l 288333 580 65) (direct (l 90573 577 510) 1) false (Free (l 370731 3 1559));
  Step (l 288334 585 142) (direct (l 90572 568 580) 1) false (Free (l 370732 3 1560));
  Step (l 288335 618 10) (direct (l 90571 565 128) 1) false (Free (l 370733 3 1561));
  Step (l 288449 619 339) (direct (l 90573 577 510) 1) false (Live (Zero 1));
  Step (l 288450 620 829) (direct (l 90572 568 580) 1) false (Free (l 370819 3 1647));
  Step (l 288452 622 3) (direct (l 90571 565 128) 1) false (Free (l 370821 3 1649));
  Step (l 288469 624 294) (direct (l 90572 568 580) 1) false (Live (Zero 1));
  Step (l 288470 640 219) (direct (l 90571 565 128) 1) false (Free (l 370832 3 1660));
  Step (l 288480 641 675) (direct (l 90571 565 128) 1) false (Live (Zero 1))].
Definition flow1:=[
  Step (l 287376 750 55) (t (l 288483 744 538) 122 0) true (Live (Zero 1));
  Step (l 287377 754 195) (t (l 287416 750 58) 60 58) true (Free (l 370370 3 1198));
  Step (l 287378 763 306) (direct (l 91070 761 76) 1) false (Free (l 370371 3 1199));
  Step (l 287405 765 206) (t (l 287416 750 58) 60 58) true (Live (Zero 1));
  Step (l 287406 766 12) (direct (l 91070 761 76) 1) false (Free (l 370389 3 1217));
  Step (l 287413 766 607) (direct (l 91070 761 76) 1) false (Live (Zero 1));
  Step (l 287040 767 891) (direct (l 91156 555 68) 1) true (Live (Zero 1));
  Step (l 287041 774 52) (direct (l 91121 766 605) 1) false (Free (l 370129 3 957));
  Step (l 287043 775 744) (direct (l 91120 568 809) 1) false (Free (l 370130 3 958));
  Step (l 287044 777 17) (direct (l 91119 566 103) 1) false (Free (l 370131 3 959));
  Step (l 287159 777 690) (direct (l 91121 766 605) 1) false (Live (Zero 1));
  Step (l 287160 778 757) (direct (l 91120 568 809) 1) false (Free (l 370213 3 1041));
  Step (l 287161 779 275) (direct (l 91119 566 103) 1) false (Free (l 370214 3 1042));
  Step (l 287177 779 755) (direct (l 91120 568 809) 1) false (Live (Zero 1));
  Step (l 287178 780 68) (direct (l 91119 566 103) 1) false (Free (l 370224 3 1052));
  Step (l 287189 780 477) (direct (l 91119 566 103) 1) false (Live (Zero 1))].
Definition flow2:=[
  Step (l 286823 783 210) (t (l 287192 783 32) 122 0) true (Live (Zero 1));
  Step (l 286824 784 79) (t (l 286865 783 213) 60 58) true (Free (l 370097 3 925));
  Step (l 286825 784 292) (direct (l 91615 784 239) 1) false (Free (l 370098 3 926));
  Step (l 286853 786 11) (t (l 286865 783 213) 60 58) true (Live (Zero 1));
  Step (l 286855 786 36) (direct (l 91615 784 239) 1) false (Free (l 370117 3 945));
  Step (l 286862 786 64) (direct (l 91615 784 239) 1) false (Live (Zero 1));
  Step (l 286483 786 90) (direct (l 91694 557 219) 1) true (Live (Zero 1));
  Step (l 286484 786 113) (direct (l 91662 786 62) 1) false (Free (l 369849 3 677));
  Step (l 286485 786 136) (direct (l 91661 569 34) 1) false (Free (l 369850 3 678));
  Step (l 286486 786 156) (direct (l 91660 566 517) 1) false (Free (l 369851 3 679));
  Step (l 286600 786 176) (direct (l 91662 786 62) 1) false (Live (Zero 1));
  Step (l 286601 786 202) (direct (l 91661 569 34) 1) false (Free (l 369931 3 759));
  Step (l 286602 786 223) (direct (l 91660 566 517) 1) false (Free (l 369932 3 760));
  Step (l 286620 786 259) (direct (l 91661 569 34) 1) false (Live (Zero 1));
  Step (l 286621 787 15) (direct (l 91660 566 517) 1) false (Free (l 369944 3 772));
  Step (l 286632 787 36) (direct (l 91660 566 517) 1) false (Live (Zero 1))].
Definition flow3:=[
  Step (l 286196 787 271) (t (l 286634 787 198) 122 0) true (Live (Zero 1));
  Step (l 286197 787 399) (t (l 286237 787 274) 60 58) true (Free (l 369785 3 613));
  Step (l 286199 787 599) (direct (l 92143 787 490) 1) false (Free (l 369786 3 614));
  Step (l 286225 787 687) (t (l 286237 787 274) 60 58) true (Live (Zero 1));
  Step (l 286226 787 752) (direct (l 92143 787 490) 1) false (Free (l 369803 3 631));
  Step (l 286234 787 781) (direct (l 92143 787 490) 1) false (Live (Zero 1));
  Step (l 285864 787 807) (direct (l 92224 560 219) 1) true (Live (Zero 1));
  Step (l 285865 787 851) (direct (l 92191 787 773) 1) false (Free (l 369555 3 383));
  Step (l 285866 787 896) (direct (l 92190 569 233) 1) false (Free (l 369556 3 384));
  Step (l 285867 787 943) (direct (l 92189 566 931) 1) false (Free (l 369557 3 385));
  Step (l 285981 788 44) (direct (l 92191 787 773) 1) false (Live (Zero 1));
  Step (l 285982 788 227) (direct (l 92190 569 233) 1) false (Free (l 369634 3 462));
  Step (l 285983 789 246) (direct (l 92189 566 931) 1) false (Free (l 369635 3 463));
  Step (l 286000 791 517) (direct (l 92190 569 233) 1) false (Live (Zero 1));
  Step (l 286001 792 497) (direct (l 92189 566 931) 1) false (Free (l 369645 3 473));
  Step (l 286011 792 1036) (direct (l 92189 566 931) 1) false (Live (Zero 1))].
Definition flow i:=if Nat.eqb i 0 then flow0 else if Nat.eqb i 1 then flow1 else if Nat.eqb i 2 then flow2 else flow3.
Definition pages:=map Z.to_nat [11;42;94;124;130;309;316;539;541;542;543;552;554;555;557;560;563;565;566;567;568;569;571;573;575;577;580;585;618;619;620;622;624;640;641;744;750;754;761;763;765;766;767;774;775;777;778;779;780;783;784;786;787;788;789;791;792;794;874].
Definition ins:=map Z.to_nat [2;3].

Definition test f g i:=certificate f g (vars i) 1 (flow i) (RV.lit 1 1).
Lemma checked:forallb (test (cache cells pages) (cache inputs ins)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Definition consumed i:=if Nat.eqb i 0 then l 288480 641 675 else if Nat.eqb i 1 then l 287189 780 477 else if Nat.eqb i 2 then l 286632 787 36 else l 286011 792 1036.
Lemma target i st:(i<4)%nat -> last (flow i) 1 st=word st (id (consumed i)).
Proof. destruct i as [|[|[|[|i]]]];intro I;try lia;reflexivity. Qed.
Theorem seen d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 flag st (id (consumed i))=true.
Proof.
 intros H U I V M K. pose proof (NpcDeepLoadTlbAlive.agree_walk _ _ _ H U I V M K) as G.
 pose proof (facts_ok _ _ _ H I V M K U G) as F.
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J.
 unfold test in J. rewrite NpcDeepLoadTlbPass.sound in J.
 pose proof (carry d st (vars i) 1 (flow i) (RV.lit 1 1) 1 H U F ltac:(lia) ltac:(split;[lia|reflexivity]) J) as E.
 unfold flag. rewrite <- (target _ _ I),E. reflexivity.
Qed.
End NpcDeepLoadTlbConsumed.
