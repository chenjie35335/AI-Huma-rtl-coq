From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero Pack Select.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutStq HumaDutStqWrite HumaDutRobDoneTally.
Module StqFastTypeQBWidthRank.
Import Stq StqWrite.
Definition sums:=[[(Pin 223295 0 485);(Pin 223296 16 651);(Pin 223297 67 410);(Pin 223298 102 719);(Pin 223299 107 124);(Pin 223300 113 79);(Pin 223301 117 535);(Pin 223302 120 238)];
[(Pin 223328 107 219);(Pin 223329 113 147);(Pin 223330 117 603);(Pin 223331 120 324);(Pin 223332 123 631);(Pin 223333 129 85);(Pin 223334 130 519);(Pin 223335 132 783)];
[(Pin 223379 107 220);(Pin 223380 113 148);(Pin 223381 117 604);(Pin 223382 120 325);(Pin 223383 123 632);(Pin 223384 129 86);(Pin 223385 130 520);(Pin 223386 132 784)];
[(Pin 223430 107 221);(Pin 223431 113 149);(Pin 223432 117 605);(Pin 223433 120 326);(Pin 223434 123 633);(Pin 223435 129 87);(Pin 223436 130 521);(Pin 223437 132 785)];
[(Pin 223483 107 222);(Pin 223484 113 150);(Pin 223485 117 606);(Pin 223486 120 327);(Pin 223487 123 634);(Pin 223488 129 88);(Pin 223489 130 522);(Pin 223490 132 786)];
[(Pin 223534 107 223);(Pin 223535 113 151);(Pin 223536 117 607);(Pin 223537 120 328);(Pin 223538 123 635);(Pin 223539 129 89);(Pin 223541 130 523);(Pin 223542 132 787)];
[(Pin 223586 107 224);(Pin 223588 113 152);(Pin 223589 117 608);(Pin 223590 120 329);(Pin 223591 123 636);(Pin 223592 129 90);(Pin 223593 130 524);(Pin 223594 132 788)];
[(Pin 223639 107 225);(Pin 223640 113 153);(Pin 223641 117 609);(Pin 223642 120 330);(Pin 223643 123 637);(Pin 223644 129 91);(Pin 223645 130 525);(Pin 223646 132 789)]].
Definition acts:=[(Pin 223260 102 787);(Pin 223261 103 25);(Pin 223262 103 58);(Pin 223263 103 88);(Pin 223264 103 115);(Pin 223265 103 139);(Pin 223266 103 160);(Pin 223267 102 788)].
Definition zero := Pin 0 0 0.
Definition source j := nth j acts zero.
Definition acc i j := nth j (nth i sums []) zero.
Definition add i j :=
 let p := source j in let r := acc i j in
 let a := match j with O => RV.lit 4 0 | S h => ref (acc i h) end in
 let x := if (j <? i)%nat then RobTally.send1 (id p) else RV.lit 4 0 in
 at_pin p 1 /\ drives r 4 (VExprBinOp VBinAdd a x).
Definition linkof p:=L (id p) (pg p) (ix p).
Definition verified f i j :=
 let p := source j in let r := acc i j in
 let a := match j with O => RV.lit 4 0 | S h => ref (acc i h) end in
 let x := if (j <? i)%nat then RobTally.send1 (id p) else RV.lit 4 0 in
 shape_b f (linkof p) 1 && drives_b f (linkof r) 4 (VExprBinOp VBinAdd a x).
Definition ps:=[0;16;67;102;103;107;113;117;120;123;129;130;132]%nat.
Lemma checked : let f:=WbRobMask.cache ps in
 forallb (fun i=>forallb (verified f i) (seq 0 8)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Definition req st j := flag_of st (source j).
Definition rank st i := RobTally.tally (req st) i.
Definition prefix st i j := rank st (Nat.min i j).
Definition term st i j := if (j <? i)%nat then req st j else false.
Lemma following st i j : prefix st i (S j) = prefix st i j + Z.b2z (term st i j).
Proof.
 unfold prefix,rank,term. destruct (j <? i)%nat eqn:L.
 - apply Nat.ltb_lt in L. rewrite !Nat.min_r by lia. reflexivity.
 - apply Nat.ltb_ge in L. rewrite !Nat.min_l by lia. now rewrite Z.add_0_r.
Qed.
Lemma valid i j : (i<8)%nat -> (j<8)%nat -> add i j.
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 pose proof (proj1 (forallb_forall _ _) C j (proj2 (in_seq 8 0 j) ltac:(lia))) as D.
 unfold verified in D. apply andb_true_iff in D as [A B].
 exact (conj (GprPositiveMask.width _ _ _ A) (GprPositiveMask.extract _ _ _ _ B)).
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma component i j : at_pin (source j) 1 ->
 G 4 (if (j <? i)%nat then RobTally.send1 (id (source j)) else RV.lit 4 0)
 (Z.b2z (term st i j)).
Proof.
 intro T. unfold term. destruct (j <? i)%nat;[|split;[cbn;lia|reflexivity]].
 pose proof (StqWrite.flagbit _ _ H _ T) as X. unfold req.
 split;[destruct (flag_of _ _);cbn;lia|].
 unfold ev,RobTally.send1,join,node,RV.cast. cbn [evalExpr].
 unfold PhysicalGuard.read in X. rewrite X. destruct (flag_of st _);reflexivity.
Qed.
Lemma pair a b x y : G 4 a x -> G 4 b y -> ev d st (VExprBinOp VBinAdd a b) = value 4 (x+y).
Proof.
 intros [X A] [Y B]. unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
 change (Sret (HMapBits (szBAdd (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (x+y)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof].
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
Lemma count i j : (i<8)%nat -> (j<8)%nat ->
 G 4 (ref (acc i j)) (prefix st i (S j)).
Proof.
 intros I. induction j as [j IH] using lt_wf_ind. intro J.
 destruct (valid i j I J) as [T R].
 assert (A:G 4 (match j with O=>RV.lit 4 0|S k=>ref (acc i k) end) (prefix st i j)).
 { destruct j;[unfold prefix,rank;rewrite Nat.min_0_r;split;[cbn;lia|reflexivity]|apply IH;lia]. }
 assert (C:0<=prefix st i (S j)<2^4).
 { unfold prefix,rank. pose proof (RobTally.range (req st) (Nat.min i (S j))). lia. }
 split;[exact C|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply resize_same;[lia|exact C|]. rewrite following. exact (pair _ _ _ _ A (component i j T)).
Qed.
Lemma total i : (i<8)%nat -> G 4 (ref (acc i 7)) (rank st i).
Proof.
 intro I. pose proof (count i 7 I ltac:(lia)) as C. unfold prefix in C.
 now rewrite Nat.min_l in C by lia.
Qed.
End Run.
End StqFastTypeQBWidthRank.
