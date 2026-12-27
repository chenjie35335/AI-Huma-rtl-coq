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

From Huma Require Import HumaDutNpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbDecision.
Module NpcDeepStaTlbAlive.
Import NpcDeepStaTlbDecision NpcDeepStaTlbWalk.
Definition tree0:=(Mux (l 285299 800 1001) 2 (direct (l 92735 514 280) 1) (Free (l 369306 3 134)) (Live (Wire 2 (direct (l 285298 800 796) 2))) Stop 
 (Mux (l 285298 800 796) 2 (direct (l 92736 520 364) 1) (Free (l 369305 3 133)) (Live (Wire 2 (direct (l 285297 800 591) 2))) Stop 
 (Mux (l 285297 800 591) 2 (direct (l 92737 796 205) 1) (Live (Wire 2 (direct (l 92738 797 886) 2))) (Live (Wire 2 (direct (l 285280 800 386) 2))) Stop 
 (Mux (l 285280 800 386) 2 (direct (l 92735 514 280) 1) (Free (l 369292 3 120)) (Live (Wire 2 (direct (l 285279 800 180) 2))) Stop 
 (Mux (l 285279 800 180) 2 (direct (l 92736 520 364) 1) (Free (l 369291 3 119)) (Live (Wire 2 (direct (l 285278 799 163) 2))) Stop 
 (Mux (l 285278 799 163) 2 (direct (l 92737 796 205) 1) (Free (l 369290 3 118)) (Live (Wire 2 (direct (l 285277 798 62) 2))) Stop 
 (Mux (l 285277 798 62) 2 (direct (l 92772 512 243) 1) (Live (Wire 2 (direct (l 285650 797 887) 2))) (Live (Zero 2)) 
 (Mux (l 285650 797 887) 2 (direct (l 92685 794 865) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 285641 797 800) 2))) Stop 
 (Mux (l 285641 797 800) 2 (direct (l 92685 794 865) 1) (Free (l 369548 3 376)) (Live (Wire 2 (direct (l 285640 797 694) 2))) Stop 
 (Mux (l 285640 797 694) 2 (t (l 285654 794 793) 60 58) (Live (Wire 2 (direct (l 285611 797 650) 2))) (Live (Zero 2)) 
 (Mux (l 285611 797 650) 2 (direct (l 92685 794 865) 1) (Free (l 369529 3 357)) (Live (Wire 2 (direct (l 285610 797 479) 2))) Stop 
 (Mux (l 285610 797 479) 2 (t (l 285654 794 793) 60 58) (Live (Wire 2 (direct (l 285609 797 180) 2))) (Free (l 369528 3 356)) 
 (Mux (l 285609 797 180) 2 (t (l 286013 794 742) 122 0) (Live (Wire 2 (direct (l 285599 796 619) 2))) (Live (Zero 2)) 
 (Mux (l 285599 796 619) 2 (direct (l 92685 794 865) 1) (Free (l 369522 3 350)) (Live (Wire 2 (direct (l 285597 796 212) 2))) Stop 
 (Mux (l 285597 796 212) 2 (t (l 285654 794 793) 60 58) (Live (Wire 2 (direct (l 285596 795 468) 2))) (Free (l 369521 3 349)) 
 (Mux (l 285596 795 468) 2 (t (l 286013 794 742) 122 0) (Live (Wire 2 (direct (l 285595 795 188) 2))) (Free (l 369520 3 348)) 
 (Mux (l 285595 795 188) 2 (direct (l 92686 512 374) 1) (Live (Cat (Wire 1 (direct (l 285572 795 33) 1)) (Wire 1 (direct (l 285578 795 34) 1)))) (Live (Zero 2)) 
 (Mux (l 285578 795 34) 1 (direct (l 92685 794 865) 1) (Free (l 369507 3 335)) (Live (Wire 1 (direct (l 285577 794 839) 1))) Stop 
 (Mux (l 285577 794 839) 1 (t (l 285654 794 793) 60 58) (Live (Wire 1 (direct (l 285575 794 788) 1))) (Free (l 369506 3 334)) 
 (Mux (l 285575 794 788) 1 (t (l 286013 794 742) 122 0) (Live (Wire 1 (direct (l 285574 514 349) 1))) (Free (l 369505 3 333)) 
 (Mux (l 285574 514 349) 1 (direct (l 92686 512 374) 1) (Live (Wire 1 (direct (l 285573 130 1115) 1))) (Free (l 369504 3 332)) 
 (Mux (l 285573 130 1115) 1 (direct (l 92700 129 685) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree1:=(Mux (l 284771 805 19) 2 (direct (l 93270 515 1) 1) (Free (l 369037 2 2164)) (Live (Wire 2 (direct (l 284770 804 504) 2))) Stop 
 (Mux (l 284770 804 504) 2 (direct (l 93271 520 430) 1) (Free (l 369036 2 2163)) (Live (Wire 2 (direct (l 284769 804 464) 2))) Stop 
 (Mux (l 284769 804 464) 2 (direct (l 93272 802 402) 1) (Live (Wire 2 (direct (l 93273 804 166) 2))) (Live (Wire 2 (direct (l 284749 804 429) 2))) Stop 
 (Mux (l 284749 804 429) 2 (direct (l 93270 515 1) 1) (Free (l 369022 2 2149)) (Live (Wire 2 (direct (l 284748 804 382) 2))) Stop 
 (Mux (l 284748 804 382) 2 (direct (l 93271 520 430) 1) (Free (l 369021 2 2148)) (Live (Wire 2 (direct (l 284747 804 350) 2))) Stop 
 (Mux (l 284747 804 350) 2 (direct (l 93272 802 402) 1) (Free (l 369020 2 2147)) (Live (Wire 2 (direct (l 284746 804 258) 2))) Stop 
 (Mux (l 284746 804 258) 2 (direct (l 93304 512 534) 1) (Live (Wire 2 (direct (l 285118 804 167) 2))) (Live (Zero 2)) 
 (Mux (l 285118 804 167) 2 (direct (l 93226 801 628) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 285109 804 79) 2))) Stop 
 (Mux (l 285109 804 79) 2 (direct (l 93226 801 628) 1) (Free (l 369283 3 111)) (Live (Wire 2 (direct (l 285108 803 726) 2))) Stop 
 (Mux (l 285108 803 726) 2 (t (l 285122 801 433) 60 58) (Live (Wire 2 (direct (l 285080 803 616) 2))) (Live (Zero 2)) 
 (Mux (l 285080 803 616) 2 (direct (l 93226 801 628) 1) (Free (l 369264 3 92)) (Live (Wire 2 (direct (l 285079 803 444) 2))) Stop 
 (Mux (l 285079 803 444) 2 (t (l 285122 801 433) 60 58) (Live (Wire 2 (direct (l 285078 803 271) 2))) (Free (l 369263 3 91)) 
 (Mux (l 285078 803 271) 2 (t (l 285424 801 383) 122 0) (Live (Wire 2 (direct (l 285069 803 31) 2))) (Live (Zero 2)) 
 (Mux (l 285069 803 31) 2 (direct (l 93226 801 628) 1) (Free (l 369257 3 85)) (Live (Wire 2 (direct (l 285068 802 409) 2))) Stop 
 (Mux (l 285068 802 409) 2 (t (l 285122 801 433) 60 58) (Live (Wire 2 (direct (l 285067 802 377) 2))) (Free (l 369256 3 84)) 
 (Mux (l 285067 802 377) 2 (t (l 285424 801 383) 122 0) (Live (Wire 2 (direct (l 285066 802 353) 2))) (Free (l 369255 3 83)) 
 (Mux (l 285066 802 353) 2 (direct (l 93227 512 665) 1) (Live (Cat (Wire 1 (direct (l 285044 802 67) 1)) (Wire 1 (direct (l 285049 802 68) 1)))) (Live (Zero 2)) 
 (Mux (l 285049 802 68) 1 (direct (l 93226 801 628) 1) (Free (l 369243 3 71)) (Live (Wire 1 (direct (l 285048 801 477) 1))) Stop 
 (Mux (l 285048 801 477) 1 (t (l 285122 801 433) 60 58) (Live (Wire 1 (direct (l 285047 801 428) 1))) (Free (l 369242 3 70)) 
 (Mux (l 285047 801 428) 1 (t (l 285424 801 383) 122 0) (Live (Wire 1 (direct (l 285046 515 70) 1))) (Free (l 369241 3 69)) 
 (Mux (l 285046 515 70) 1 (direct (l 93227 512 665) 1) (Live (Wire 1 (direct (l 285045 130 1117) 1))) (Free (l 369240 3 68)) 
 (Mux (l 285045 130 1117) 1 (direct (l 93240 129 686) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).
Definition tree2:=(Mux (l 284264 807 290) 2 (direct (l 94007 516 1) 1) (Free (l 368777 2 1904)) (Live (Wire 2 (direct (l 284263 807 270) 2))) Stop 
 (Mux (l 284263 807 270) 2 (direct (l 94008 520 496) 1) (Free (l 368776 2 1903)) (Live (Wire 2 (direct (l 284262 807 250) 2))) Stop 
 (Mux (l 284262 807 250) 2 (direct (l 94009 806 672) 1) (Live (Wire 2 (direct (l 94010 807 155) 2))) (Live (Wire 2 (direct (l 284246 807 231) 2))) Stop 
 (Mux (l 284246 807 231) 2 (direct (l 94007 516 1) 1) (Free (l 368764 2 1891)) (Live (Wire 2 (direct (l 284245 807 213) 2))) Stop 
 (Mux (l 284245 807 213) 2 (direct (l 94008 520 496) 1) (Free (l 368763 2 1890)) (Live (Wire 2 (direct (l 284243 807 195) 2))) Stop 
 (Mux (l 284243 807 195) 2 (direct (l 94009 806 672) 1) (Free (l 368761 2 1888)) (Live (Wire 2 (direct (l 284242 807 177) 2))) Stop 
 (Mux (l 284242 807 177) 2 (direct (l 94045 512 825) 1) (Live (Wire 2 (direct (l 284589 807 156) 2))) (Live (Zero 2)) 
 (Mux (l 284589 807 156) 2 (direct (l 93952 805 582) 1) (Live (Zero 2)) (Live (Wire 2 (direct (l 284581 807 134) 2))) Stop 
 (Mux (l 284581 807 134) 2 (direct (l 93952 805 582) 1) (Free (l 369012 2 2139)) (Live (Wire 2 (direct (l 284580 807 93) 2))) Stop 
 (Mux (l 284580 807 93) 2 (t (l 284593 805 192) 60 58) (Live (Wire 2 (direct (l 284553 807 52) 2))) (Live (Zero 2)) 
 (Mux (l 284553 807 52) 2 (direct (l 93952 805 582) 1) (Free (l 368994 2 2121)) (Live (Wire 2 (direct (l 284552 807 11) 2))) Stop 
 (Mux (l 284552 807 11) 2 (t (l 284593 805 192) 60 58) (Live (Wire 2 (direct (l 284551 806 814) 2))) (Free (l 368993 2 2120)) 
 (Mux (l 284551 806 814) 2 (t (l 284900 805 139) 122 0) (Live (Wire 2 (direct (l 284543 806 705) 2))) (Live (Zero 2)) 
 (Mux (l 284543 806 705) 2 (direct (l 93952 805 582) 1) (Free (l 368987 2 2114)) (Live (Wire 2 (direct (l 284542 806 679) 2))) Stop 
 (Mux (l 284542 806 679) 2 (t (l 284593 805 192) 60 58) (Live (Wire 2 (direct (l 284541 806 649) 2))) (Free (l 368986 2 2113)) 
 (Mux (l 284541 806 649) 2 (t (l 284900 805 139) 122 0) (Live (Wire 2 (direct (l 284540 806 563) 2))) (Free (l 368985 2 2112)) 
 (Mux (l 284540 806 563) 2 (direct (l 93953 513 1) 1) (Live (Cat (Wire 1 (direct (l 284520 806 213) 1)) (Wire 1 (direct (l 284525 806 214) 1)))) (Live (Zero 2)) 
 (Mux (l 284525 806 214) 1 (direct (l 93952 805 582) 1) (Free (l 368973 2 2100)) (Live (Wire 1 (direct (l 284524 805 302) 1))) Stop 
 (Mux (l 284524 805 302) 1 (t (l 284593 805 192) 60 58) (Live (Wire 1 (direct (l 284523 805 187) 1))) (Free (l 368972 2 2099)) 
 (Mux (l 284523 805 187) 1 (t (l 284900 805 139) 122 0) (Live (Wire 1 (direct (l 284522 516 70) 1))) (Free (l 368971 2 2098)) 
 (Mux (l 284522 516 70) 1 (direct (l 93953 513 1) 1) (Live (Wire 1 (direct (l 284521 130 1119) 1))) (Free (l 368970 2 2097)) 
 (Mux (l 284521 130 1119) 1 (direct (l 93975 129 687) 1) (Live (Zero 1)) One Stop Stop) Stop) Stop) Stop)) Stop) Stop) Stop)) Stop) Stop)) Stop))) Stop))))))).

Definition tree i:=if Nat.eqb i 0 then tree0 else if Nat.eqb i 1 then tree1 else tree2.
Definition pages:=map Z.to_nat [129;130;512;513;514;515;516;520;794;795;796;797;798;799;800;801;802;803;804;805;806;807].
Definition ins:=map Z.to_nat [2;3].

Definition verify f g i:=verified f g i (tree i).
Lemma pins:forallb (verify (cache cells pages) (cache inputs ins)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma agree_walk d st i:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 agree st (guards i).
Proof.
 intros H U I V M K. exact (accept _ _ _ (tree i) pages ins H U I V M K
  (proj1 (forallb_forall _ _) pins i ltac:(apply in_seq;lia))).
Qed.
End NpcDeepStaTlbAlive.
