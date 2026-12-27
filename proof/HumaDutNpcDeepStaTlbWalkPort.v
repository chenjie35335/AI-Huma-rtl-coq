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

From Huma Require Import HumaDutNpcDeepStaTlbPack HumaDutNpcDeepStaTlbLane.
Import NpcDeepStaTlbPack.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbPass HumaDutNpcDeepStaTlbAlive.
Module NpcDeepStaTlbWalkPort.
Import NpcDeepStaTlbWalk NpcDeepStaTlbPass.
Definition path0:=[
  Step (l 285579 795 190) (direct (l 92700 129 685) 1) false (Live (Zero 32));
  Step (l 285580 795 470) (direct (l 92686 512 374) 1) true (Free (l 369508 3 336));
  Step (l 285581 796 214) (t (l 286013 794 742) 122 0) true (Free (l 369509 3 337));
  Step (l 285582 796 621) (t (l 285654 794 793) 60 58) true (Free (l 369510 3 338));
  Step (l 285583 797 182) (direct (l 92685 794 865) 1) false (Free (l 369511 3 339));
  Step (l 285590 797 481) (direct (l 92686 512 374) 1) true (Live (Zero 32));
  Step (l 285591 797 652) (t (l 286013 794 742) 122 0) true (Free (l 369517 3 345));
  Step (l 285592 797 696) (t (l 285654 794 793) 60 58) true (Free (l 369518 3 346));
  Step (l 285594 797 802) (direct (l 92685 794 865) 1) false (Free (l 369519 3 347));
  Step (l 285605 797 889) (t (l 286013 794 742) 122 0) true (Live (Zero 32));
  Step (l 285606 798 64) (t (l 285654 794 793) 60 58) true (Free (l 369526 3 354));
  Step (l 285607 799 165) (direct (l 92685 794 865) 1) false (Free (l 369527 3 355));
  Step (l 285637 800 182) (t (l 285654 794 793) 60 58) true (Live (Zero 32));
  Step (l 285639 800 388) (direct (l 92685 794 865) 1) false (Free (l 369547 3 375));
  Step (l 285648 800 593) (direct (l 92685 794 865) 1) false (Live (Zero 32));
  Step (l 285406 800 798) (direct (l 92772 512 243) 1) true (Live (Zero 32));
  Step (l 285407 800 1003) (direct (l 92737 796 205) 1) false (Free (l 369383 3 211));
  Step (l 285409 801 16) (direct (l 92736 520 364) 1) false (Free (l 369384 3 212));
  Step (l 285410 801 222) (direct (l 92735 514 280) 1) false (Free (l 369385 3 213))].
Definition path1:=[
  Step (l 285051 802 355) (direct (l 93240 129 686) 1) false (Live (Zero 32));
  Step (l 285052 802 379) (direct (l 93227 512 665) 1) true (Free (l 369244 3 72));
  Step (l 285053 802 411) (t (l 285424 801 383) 122 0) true (Free (l 369245 3 73));
  Step (l 285054 803 33) (t (l 285122 801 433) 60 58) true (Free (l 369246 3 74));
  Step (l 285055 803 273) (direct (l 93226 801 628) 1) false (Free (l 369247 3 75));
  Step (l 285061 803 446) (direct (l 93227 512 665) 1) true (Live (Zero 32));
  Step (l 285062 803 618) (t (l 285424 801 383) 122 0) true (Free (l 369252 3 80));
  Step (l 285064 803 728) (t (l 285122 801 433) 60 58) true (Free (l 369253 3 81));
  Step (l 285065 804 81) (direct (l 93226 801 628) 1) false (Free (l 369254 3 82));
  Step (l 285075 804 169) (t (l 285424 801 383) 122 0) true (Live (Zero 32));
  Step (l 285076 804 260) (t (l 285122 801 433) 60 58) true (Free (l 369261 3 89));
  Step (l 285077 804 352) (direct (l 93226 801 628) 1) false (Free (l 369262 3 90));
  Step (l 285106 804 384) (t (l 285122 801 433) 60 58) true (Live (Zero 32));
  Step (l 285107 804 431) (direct (l 93226 801 628) 1) false (Free (l 369282 3 110));
  Step (l 285117 804 466) (direct (l 93226 801 628) 1) false (Live (Zero 32));
  Step (l 284881 804 506) (direct (l 93304 512 534) 1) true (Live (Zero 32));
  Step (l 284882 805 21) (direct (l 93272 802 402) 1) false (Free (l 369118 2 2245));
  Step (l 284883 805 59) (direct (l 93271 520 430) 1) false (Free (l 369119 2 2246));
  Step (l 284884 805 89) (direct (l 93270 515 1) 1) false (Free (l 369120 2 2247))].
Definition path2:=[
  Step (l 284526 806 565) (direct (l 93975 129 687) 1) false (Live (Zero 32));
  Step (l 284527 806 651) (direct (l 93953 513 1) 1) true (Free (l 368974 2 2101));
  Step (l 284528 806 681) (t (l 284900 805 139) 122 0) true (Free (l 368975 2 2102));
  Step (l 284529 806 707) (t (l 284593 805 192) 60 58) true (Free (l 368976 2 2103));
  Step (l 284530 806 816) (direct (l 93952 805 582) 1) false (Free (l 368977 2 2104));
  Step (l 284536 807 13) (direct (l 93953 513 1) 1) true (Live (Zero 32));
  Step (l 284537 807 54) (t (l 284900 805 139) 122 0) true (Free (l 368982 2 2109));
  Step (l 284538 807 95) (t (l 284593 805 192) 60 58) true (Free (l 368983 2 2110));
  Step (l 284539 807 136) (direct (l 93952 805 582) 1) false (Free (l 368984 2 2111));
  Step (l 284548 807 158) (t (l 284900 805 139) 122 0) true (Live (Zero 32));
  Step (l 284549 807 179) (t (l 284593 805 192) 60 58) true (Free (l 368991 2 2118));
  Step (l 284550 807 197) (direct (l 93952 805 582) 1) false (Free (l 368992 2 2119));
  Step (l 284578 807 215) (t (l 284593 805 192) 60 58) true (Live (Zero 32));
  Step (l 284579 807 234) (direct (l 93952 805 582) 1) false (Free (l 369011 2 2138));
  Step (l 284588 807 253) (direct (l 93952 805 582) 1) false (Live (Zero 32));
  Step (l 284368 807 274) (direct (l 94045 512 825) 1) true (Live (Zero 32));
  Step (l 284369 807 294) (direct (l 94009 806 672) 1) false (Free (l 368852 2 1979));
  Step (l 284370 807 315) (direct (l 94008 520 496) 1) false (Free (l 368853 2 1980));
  Step (l 284371 807 335) (direct (l 94007 516 1) 1) false (Free (l 368854 2 1981))].
Definition path i:=if Nat.eqb i 0 then path0 else if Nat.eqb i 1 then path1 else path2.
Definition pages:=map Z.to_nat [129;512;513;514;515;516;520;794;795;796;797;798;799;800;801;802;803;804;805;806;807].
Definition ins:=map Z.to_nat [2;3].

Definition fields i:=packed (source i) (cols i).
Definition tests f g i:=check f g (vars i) (path i) (fields i).
Lemma checked:forallb (tests (cache cells pages) (cache inputs ins)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma paired i:(i<3)%nat -> finish (path i) (fields i)=Wire 32 (direct (response i) 32).
Proof. destruct i as [|[|[|i]]];intro I;try lia;reflexivity. Qed.
Theorem computed d st i:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 walk_address st i=pa st (source i).
Proof.
 intros H U I V M K.
 pose proof (NpcDeepStaTlbAlive.agree_walk _ _ _ H U I V M K) as G.
 pose proof (facts_ok _ _ _ H I V M K U G) as F.
 pose proof (NpcDeepStaTlbPack.restore NpcDeepStaTlbWalk.pages NpcDeepStaTlbWalk.ins (source i) (guards i) (cols i)
   (proj1 (forallb_forall _ _) verify_all i ltac:(apply in_seq;lia))) as A.
 pose proof (valid_ok _ (proj1 (andb_prop _ _ A))) as B.
 pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as J.
 unfold tests in J. rewrite NpcDeepStaTlbPass.restore in J.
 pose proof (preserved _ _ (vars i) (path i) (fields i) H U F B eq_refl J) as D. rewrite (paired _ I) in D.
 exact (eq_trans D (exact_pa _ _ _ H U I G)).
Qed.
End NpcDeepStaTlbWalkPort.
