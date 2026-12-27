From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobMask HumaDutReadRoute.

From Huma Require Import HumaDutGprPermitPins HumaDutCsrIrq.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

Module StqFastTypeQBDReady.
Import ReadZero.
Record row := Row {valid:link; c0:link; r0:link; c1:link; r1:link; c2:link; ready:link}.
Definition ps:=[103;107;114;118;853;854]%nat.
Definition rows:=[Row (ReadZero.L 243364 853 1483) (ReadZero.L 31586 103 819) (ReadZero.L 31587 107 662) (ReadZero.L 31588 103 820) (ReadZero.L 31589 114 338) (ReadZero.L 31590 103 821) (ReadZero.L 31591 118 156);
Row (ReadZero.L 243595 854 229) (ReadZero.L 31644 103 822) (ReadZero.L 31645 107 663) (ReadZero.L 31646 103 823) (ReadZero.L 31647 114 339) (ReadZero.L 31648 103 824) (ReadZero.L 31650 118 157);
Row (ReadZero.L 243628 854 262) (ReadZero.L 31703 103 825) (ReadZero.L 31704 107 664) (ReadZero.L 31705 103 826) (ReadZero.L 31706 114 340) (ReadZero.L 31707 103 827) (ReadZero.L 31708 118 158);
Row (ReadZero.L 243661 854 295) (ReadZero.L 31762 103 828) (ReadZero.L 31763 107 665) (ReadZero.L 31764 103 829) (ReadZero.L 31765 114 341) (ReadZero.L 31766 103 830) (ReadZero.L 31767 118 159);
Row (ReadZero.L 243694 854 328) (ReadZero.L 31820 103 831) (ReadZero.L 31821 107 666) (ReadZero.L 31822 103 832) (ReadZero.L 31823 114 342) (ReadZero.L 31824 103 833) (ReadZero.L 31825 118 160);
Row (ReadZero.L 243727 854 361) (ReadZero.L 31878 103 834) (ReadZero.L 31879 107 667) (ReadZero.L 31880 103 835) (ReadZero.L 31881 114 343) (ReadZero.L 31882 103 836) (ReadZero.L 31883 118 161);
Row (ReadZero.L 243760 854 394) (ReadZero.L 31936 103 837) (ReadZero.L 31937 107 668) (ReadZero.L 31938 103 838) (ReadZero.L 31939 114 344) (ReadZero.L 31940 103 839) (ReadZero.L 31941 118 162);
Row (ReadZero.L 243793 854 427) (ReadZero.L 31993 103 840) (ReadZero.L 31994 107 669) (ReadZero.L 31995 103 841) (ReadZero.L 31996 114 345) (ReadZero.L 31997 103 842) (ReadZero.L 31998 118 163);
Row (ReadZero.L 243826 854 460) (ReadZero.L 32049 103 843) (ReadZero.L 32050 107 670) (ReadZero.L 32052 103 844) (ReadZero.L 32053 114 346) (ReadZero.L 32054 103 845) (ReadZero.L 32055 118 164);
Row (ReadZero.L 243859 854 493) (ReadZero.L 32106 103 846) (ReadZero.L 32107 107 671) (ReadZero.L 32108 103 847) (ReadZero.L 32109 114 347) (ReadZero.L 32110 103 848) (ReadZero.L 32111 118 165);
Row (ReadZero.L 243397 854 31) (ReadZero.L 32163 103 849) (ReadZero.L 32164 107 672) (ReadZero.L 32165 103 850) (ReadZero.L 32166 114 348) (ReadZero.L 32167 103 851) (ReadZero.L 32168 118 166);
Row (ReadZero.L 243430 854 64) (ReadZero.L 32220 103 852) (ReadZero.L 32221 107 673) (ReadZero.L 32222 103 853) (ReadZero.L 32223 114 349) (ReadZero.L 32224 103 854) (ReadZero.L 32226 118 167);
Row (ReadZero.L 243463 854 97) (ReadZero.L 32278 103 855) (ReadZero.L 32279 107 674) (ReadZero.L 32280 103 856) (ReadZero.L 32281 114 350) (ReadZero.L 32282 103 857) (ReadZero.L 32283 118 168);
Row (ReadZero.L 243496 854 130) (ReadZero.L 32334 103 858) (ReadZero.L 32335 107 675) (ReadZero.L 32336 103 859) (ReadZero.L 32337 114 351) (ReadZero.L 32338 103 860) (ReadZero.L 32339 118 169);
Row (ReadZero.L 243529 854 163) (ReadZero.L 32390 103 861) (ReadZero.L 32391 107 676) (ReadZero.L 32392 103 862) (ReadZero.L 32393 114 352) (ReadZero.L 32394 103 863) (ReadZero.L 32395 118 170);
Row (ReadZero.L 243562 854 196) (ReadZero.L 32448 103 864) (ReadZero.L 32449 107 677) (ReadZero.L 32450 103 865) (ReadZero.L 32451 114 353) (ReadZero.L 32452 103 866) (ReadZero.L 32453 118 171)].

Definition z:=L 0 0 0.
Definition at_row i := nth i rows (Row z z z z z z z).
Definition stage f a b c:=shape_b f b 1 && drives_b f c 1 (la (op a) (op b)).
Definition check f p:= shape_b f (valid p) 1 &&
 stage f (valid p) (c0 p) (r0 p) && stage f (r0 p) (c1 p) (r1 p) && stage f (r1 p) (c2 p) (ready p).
Lemma cert : let f:=WbRobMask.cache ps in forallb (check f) rows=true.
Proof. vm_compute;reflexivity. Qed.
Definition live st i:=flag st (id (valid (at_row i))).
Theorem eligible d st i : observed d st -> (i<16)%nat ->
 flag st (id (ready (at_row i)))=true -> live st i=true.
Proof.
 intros H I. pose proof (proj1 (forallb_forall _ _) cert _ (@nth_In _ i rows (Row z z z z z z z) I)) as T.
 change (check (WbRobMask.cache ps) (at_row i)=true) in T.
 unfold check,stage in T. rewrite !andb_true_iff in T. destruct T as (((V & [C0 R0]) & [C1 R1]) & [C2 R2]).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R0)
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ V))
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C0))) as A.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R1) A
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C1))) as B.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ R2) B
   (tap_bit _ _ H _ _ _ (GprPositiveMask.width _ _ _ C2))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. intros [[[U _] _] _]. exact U.
Qed.
End StqFastTypeQBDReady.
