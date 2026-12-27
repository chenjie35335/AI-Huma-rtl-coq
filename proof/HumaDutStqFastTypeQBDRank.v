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
Module StqFastTypeQBDRank.
Import Stq StqWrite.
Definition sums:=[[(Pin 223295 0 485);(Pin 223296 16 651);(Pin 223297 67 410);(Pin 223298 102 719);(Pin 223299 107 124);(Pin 223300 113 79);(Pin 223301 117 535);(Pin 223302 120 238)];
[(Pin 223337 107 226);(Pin 223338 113 154);(Pin 223339 117 610);(Pin 223340 120 331);(Pin 223341 123 638);(Pin 223342 129 92);(Pin 223343 130 526);(Pin 223344 132 790)];
[(Pin 223389 107 227);(Pin 223390 113 155);(Pin 223391 117 611);(Pin 223392 120 332);(Pin 223393 123 639);(Pin 223395 129 93);(Pin 223396 130 527);(Pin 223397 132 791)];
[(Pin 223440 107 228);(Pin 223441 113 156);(Pin 223442 117 612);(Pin 223443 120 333);(Pin 223444 123 640);(Pin 223445 129 94);(Pin 223446 130 528);(Pin 223447 132 792)];
[(Pin 223493 107 229);(Pin 223494 113 157);(Pin 223495 117 613);(Pin 223496 120 334);(Pin 223497 123 641);(Pin 223498 129 95);(Pin 223499 130 529);(Pin 223500 132 793)];
[(Pin 223545 107 230);(Pin 223546 113 158);(Pin 223547 117 614);(Pin 223548 120 335);(Pin 223549 123 642);(Pin 223550 129 96);(Pin 223551 130 530);(Pin 223552 132 794)];
[(Pin 223596 107 231);(Pin 223597 113 159);(Pin 223598 117 615);(Pin 223599 120 336);(Pin 223600 123 643);(Pin 223602 129 97);(Pin 223603 130 531);(Pin 223604 132 795)];
[(Pin 223649 107 232);(Pin 223650 113 160);(Pin 223651 117 616);(Pin 223652 120 337);(Pin 223653 123 644);(Pin 223654 129 98);(Pin 223655 130 532);(Pin 223656 132 796)]].
Definition acts:=[(Pin 223267 102 788);(Pin 223269 103 26);(Pin 223270 103 59);(Pin 223271 103 89);(Pin 223272 103 116);(Pin 223273 103 140);(Pin 223274 103 161);(Pin 223275 102 777)].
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
End StqFastTypeQBDRank.
