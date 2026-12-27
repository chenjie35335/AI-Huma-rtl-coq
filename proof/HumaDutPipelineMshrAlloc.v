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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadBits HumaDutExLoadResponse.
Module PipelineMshrAlloc.
Import ExLoadBits.
Section Pins.
Variables d st:State.
Hypothesis H:observed d st.
Variable i:Z.
Hypothesis I:0<=i<8.
Definition low a:=Z.testbit (word st (id a)) i=false.
Lemma read a:atwidth a 8 -> models d st 8 (op a) (test (word st (id a))).
Proof. intro A. apply from_good. exact (PhysicalPc.get _ _ H _ _ _ _ A). Qed.
Lemma mask a b c:atwidth a 8 -> atwidth b 8 -> drives c 8 (both (op a) (op b)) ->
 low a -> low c.
Proof.
 intros A B C Z0. unfold low in *. change (test (word st (id c)) i=false).
 rewrite (drive d st H _ 8 _ _ ltac:(lia) C (conjunction d st _ _ _ _ _ (read _ A) (read _ B)) i I).
 unfold test. now rewrite Z0.
Qed.
Lemma merge a b c:atwidth a 8 -> atwidth b 8 -> drives c 8 (either (op a) (op b)) ->
 low a -> low b -> low c.
Proof.
 intros A B C X Y. unfold low in *. change (test (word st (id c)) i=false).
 rewrite (drive d st H _ 8 _ _ ltac:(lia) C (disjunction d st _ _ _ _ _ (read _ A) (read _ B)) i I).
 unfold test. now rewrite X,Y.
Qed.
Lemma gate a b c:atwidth a 1 -> atwidth b 8 -> drives c 8 (VExprCond (op a) (op b) (RV.lit 8 0)) ->
 low b -> low c.
Proof.
 intros A B C X. unfold low in *.
 rewrite (ExLoadResponse.conditional d st H _ 8 _ _ _ _ _ 0 ltac:(lia) C
    (tap_bit _ _ H _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B) ltac:(split;[lia|reflexivity])).
 destruct (flag _ _);[exact X|apply Z.bits_0].
Qed.
Lemma start a c:atwidth a 8 -> drives c 8 (invert (RV.resize 8 (op a))) ->
 Z.testbit (word st (id a)) i=true -> low c.
Proof.
 intros A C X. unfold low. change (test (word st (id c)) i=false).
 rewrite (drive d st H _ 8 _ _ ltac:(lia) C (inverted d st _ _ _ (sized d st 8 _ _ ltac:(lia) (read _ A))) i I).
 unfold test. now rewrite X.
Qed.
End Pins.
Theorem exclusive d st i:observed d st -> 0<=i<8 ->
 Z.testbit (word st 186007) i=true -> Z.testbit (word st 185794) i=false.
Proof.
 intros H I U. destruct (Z.testbit (word st 185794) i) eqn:V;[|reflexivity].
 pose proof (start d st H i I (L 185794 300 282) (L 185796 304 70) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) V) as P185796.
 pose proof (mask d st H i I (L 185796 304 70) (L 185815 310 119) (L 185816 318 862)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185796) as P185816.
 pose proof (gate d st H i (L 185819 355 31) (L 185816 318 862) (L 185820 355 627)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185816) as P185820.
 pose proof (mask d st H i I (L 185796 304 70) (L 185821 357 31) (L 185822 357 438)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185796) as P185822.
 pose proof (mask d st H i I (L 185822 357 438) (L 185844 359 562) (L 185845 360 187)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185822) as P185845.
 pose proof (gate d st H i (L 185848 355 32) (L 185845 360 187) (L 185849 364 7)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185845) as P185849.
 pose proof (mask d st H i I (L 185822 357 438) (L 185850 375 38) (L 185851 378 486)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185822) as P185851.
 pose proof (mask d st H i I (L 185851 378 486) (L 185875 382 139) (L 185876 383 955)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185851) as P185876.
 pose proof (gate d st H i (L 185878 355 33) (L 185876 383 955) (L 185880 385 110)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185876) as P185880.
 pose proof (mask d st H i I (L 185851 378 486) (L 185881 387 371) (L 185882 389 241)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185851) as P185882.
 pose proof (mask d st H i I (L 185882 389 241) (L 185906 394 513) (L 185907 401 273)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185882) as P185907.
 pose proof (gate d st H i (L 185909 355 34) (L 185907 401 273) (L 185910 404 127)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185907) as P185910.
 pose proof (mask d st H i I (L 185882 389 241) (L 185911 407 208) (L 185912 414 108)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185882) as P185912.
 pose proof (mask d st H i I (L 185912 414 108) (L 185933 417 288) (L 185935 419 176)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185912) as P185935.
 pose proof (gate d st H i (L 185937 319 49) (L 185935 419 176) (L 185938 424 117)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185935) as P185938.
 pose proof (mask d st H i I (L 185912 414 108) (L 185940 427 800) (L 185941 432 139)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185912) as P185941.
 pose proof (mask d st H i I (L 185941 432 139) (L 185964 438 98) (L 185965 441 332)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185941) as P185965.
 pose proof (gate d st H i (L 185968 332 45) (L 185965 441 332) (L 185969 445 239)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185965) as P185969.
 pose proof (mask d st H i I (L 185941 432 139) (L 185970 448 69) (L 185972 451 446)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185941) as P185972.
 pose proof (mask d st H i I (L 185972 451 446) (L 185995 453 268) (L 185996 455 545)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185972) as P185996.
 pose proof (gate d st H i (L 185998 345 53) (L 185996 455 545) (L 185999 457 361)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185996) as P185999.
 pose proof (merge d st H i I (L 185820 355 627) (L 185849 364 7) (L 186002 375 40)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P185820 P185849) as P186002.
 pose proof (merge d st H i I (L 186002 375 40) (L 185880 385 110) (L 186003 387 373)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P186002 P185880) as P186003.
 pose proof (merge d st H i I (L 186003 387 373) (L 185910 404 127) (L 186004 407 210)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P186003 P185910) as P186004.
 pose proof (merge d st H i I (L 186004 407 210) (L 185938 424 117) (L 186005 427 802)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P186004 P185938) as P186005.
 pose proof (merge d st H i I (L 186005 427 802) (L 185969 445 239) (L 186006 448 71)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P186005 P185969) as P186006.
 pose proof (merge d st H i I (L 186006 448 71) (L 185999 457 361) (L 186007 461 176)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) P186006 P185999) as P186007.
 exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym U) P186007))).
Qed.
End PipelineMshrAlloc.
