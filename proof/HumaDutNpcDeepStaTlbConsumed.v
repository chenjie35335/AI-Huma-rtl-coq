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

From Huma Require Import HumaDutNpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbPass HumaDutNpcDeepStaTlbAlive.
Module NpcDeepStaTlbConsumed.
Import NpcDeepStaTlbPass NpcDeepStaTlbWalk.
Definition flow0:=[
  Step (l 285612 794 790) (t (l 286013 794 742) 122 0) true (Live (Zero 1));
  Step (l 285615 794 840) (t (l 285654 794 793) 60 58) true (Free (l 369531 3 359));
  Step (l 285616 795 35) (direct (l 92685 794 865) 1) false (Free (l 369532 3 360));
  Step (l 285642 795 189) (t (l 285654 794 793) 60 58) true (Live (Zero 1));
  Step (l 285643 795 469) (direct (l 92685 794 865) 1) false (Free (l 369549 3 377));
  Step (l 285651 796 213) (direct (l 92685 794 865) 1) false (Live (Zero 1));
  Step (l 285281 796 620) (direct (l 92772 512 243) 1) true (Live (Zero 1));
  Step (l 285282 797 181) (direct (l 92737 796 205) 1) false (Free (l 369293 3 121));
  Step (l 285283 797 480) (direct (l 92736 520 364) 1) false (Free (l 369294 3 122));
  Step (l 285284 797 651) (direct (l 92735 514 280) 1) false (Free (l 369295 3 123));
  Step (l 285391 797 695) (direct (l 92737 796 205) 1) false (Live (Zero 1));
  Step (l 285392 797 801) (direct (l 92736 520 364) 1) false (Free (l 369375 3 203));
  Step (l 285393 797 888) (direct (l 92735 514 280) 1) false (Free (l 369376 3 204));
  Step (l 285411 798 63) (direct (l 92736 520 364) 1) false (Live (Zero 1));
  Step (l 285412 799 164) (direct (l 92735 514 280) 1) false (Free (l 369386 3 214));
  Step (l 285422 800 181) (direct (l 92735 514 280) 1) false (Live (Zero 1))].
Definition flow1:=[
  Step (l 285082 801 430) (t (l 285424 801 383) 122 0) true (Live (Zero 1));
  Step (l 285083 801 478) (t (l 285122 801 433) 60 58) true (Free (l 369265 3 93));
  Step (l 285084 802 69) (direct (l 93226 801 628) 1) false (Free (l 369266 3 94));
  Step (l 285110 802 354) (t (l 285122 801 433) 60 58) true (Live (Zero 1));
  Step (l 285111 802 378) (direct (l 93226 801 628) 1) false (Free (l 369284 3 112));
  Step (l 285119 802 410) (direct (l 93226 801 628) 1) false (Live (Zero 1));
  Step (l 284750 803 32) (direct (l 93304 512 534) 1) true (Live (Zero 1));
  Step (l 284751 803 272) (direct (l 93272 802 402) 1) false (Free (l 369023 2 2150));
  Step (l 284753 803 445) (direct (l 93271 520 430) 1) false (Free (l 369025 2 2152));
  Step (l 284754 803 617) (direct (l 93270 515 1) 1) false (Free (l 369026 2 2153));
  Step (l 284868 803 727) (direct (l 93272 802 402) 1) false (Live (Zero 1));
  Step (l 284869 804 80) (direct (l 93271 520 430) 1) false (Free (l 369110 2 2237));
  Step (l 284870 804 168) (direct (l 93270 515 1) 1) false (Free (l 369111 2 2238));
  Step (l 284886 804 259) (direct (l 93271 520 430) 1) false (Live (Zero 1));
  Step (l 284887 804 351) (direct (l 93270 515 1) 1) false (Free (l 369121 2 2248));
  Step (l 284897 804 383) (direct (l 93270 515 1) 1) false (Live (Zero 1))].
Definition flow2:=[
  Step (l 284554 805 189) (t (l 284900 805 139) 122 0) true (Live (Zero 1));
  Step (l 284555 805 303) (t (l 284593 805 192) 60 58) true (Free (l 368995 2 2122));
  Step (l 284556 806 215) (direct (l 93952 805 582) 1) false (Free (l 368996 2 2123));
  Step (l 284582 806 564) (t (l 284593 805 192) 60 58) true (Live (Zero 1));
  Step (l 284583 806 650) (direct (l 93952 805 582) 1) false (Free (l 369013 2 2140));
  Step (l 284590 806 680) (direct (l 93952 805 582) 1) false (Live (Zero 1));
  Step (l 284247 806 706) (direct (l 94045 512 825) 1) true (Live (Zero 1));
  Step (l 284248 806 815) (direct (l 94009 806 672) 1) false (Free (l 368765 2 1892));
  Step (l 284249 807 12) (direct (l 94008 520 496) 1) false (Free (l 368766 2 1893));
  Step (l 284250 807 53) (direct (l 94007 516 1) 1) false (Free (l 368767 2 1894));
  Step (l 284354 807 94) (direct (l 94009 806 672) 1) false (Live (Zero 1));
  Step (l 284355 807 135) (direct (l 94008 520 496) 1) false (Free (l 368844 2 1971));
  Step (l 284356 807 157) (direct (l 94007 516 1) 1) false (Free (l 368845 2 1972));
  Step (l 284372 807 178) (direct (l 94008 520 496) 1) false (Live (Zero 1));
  Step (l 284373 807 196) (direct (l 94007 516 1) 1) false (Free (l 368855 2 1982));
  Step (l 284382 807 214) (direct (l 94007 516 1) 1) false (Live (Zero 1))].
Definition flow i:=if Nat.eqb i 0 then flow0 else if Nat.eqb i 1 then flow1 else flow2.
Definition pages:=map Z.to_nat [512;514;515;516;520;794;795;796;797;798;799;800;801;802;803;804;805;806;807].
Definition ins:=map Z.to_nat [2;3].

Definition test f g i:=certificate f g (vars i) 1 (flow i) (RV.lit 1 1).
Lemma checked:forallb (test (cache cells pages) (cache inputs ins)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Definition consumed i:=if Nat.eqb i 0 then l 285422 800 181 else if Nat.eqb i 1 then l 284897 804 383 else l 284382 807 214.
Lemma target i st:(i<3)%nat -> last (flow i) 1 st=word st (id (consumed i)).
Proof. destruct i as [|[|[|i]]];intro I;try lia;reflexivity. Qed.
Theorem seen d st i:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 flag st (id (consumed i))=true.
Proof.
 intros H U I V M K. pose proof (NpcDeepStaTlbAlive.agree_walk _ _ _ H U I V M K) as G.
 pose proof (facts_ok _ _ _ H I V M K U G) as F.
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J.
 unfold test in J. rewrite NpcDeepStaTlbPass.sound in J.
 pose proof (carry d st (vars i) 1 (flow i) (RV.lit 1 1) 1 H U F ltac:(lia) ltac:(split;[lia|reflexivity]) J) as E.
 unfold flag. rewrite <- (target _ _ I),E. reflexivity.
Qed.
End NpcDeepStaTlbConsumed.
