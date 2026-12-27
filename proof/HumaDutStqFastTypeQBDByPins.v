From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchTree.
From Huma Require Import HumaDutStateNextFresh.
From Huma Require Import HumaDutStateNextGrant.
From Huma Require Import HumaDutStateNextMap.

From Huma Require Import HumaDutMoveSample.
Import StateNextMap MatchTree.

From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutStqFastTypeQBDMux.
Module StqFastTypeQBDByPins.
Import StateNextMap MatchTree.
Local Definition pin_at (k p i:Z) := ReadZero.L k (Z.to_nat p) (Z.to_nat i).
Definition hit_rows:=[
 [];
 [pin_at 177825 102 754];
 [pin_at 178459 102 757;pin_at 178498 102 793];
 [pin_at 179085 102 760;pin_at 179148 102 796;pin_at 179182 103 31];
 [pin_at 179761 102 763;pin_at 179805 103 1;pin_at 179871 103 34;pin_at 179907 103 64];
 [pin_at 180464 102 766;pin_at 180516 103 4;pin_at 180554 103 37;pin_at 180619 103 67;pin_at 180653 103 94];
 [pin_at 181201 102 769;pin_at 181248 103 7;pin_at 181285 103 40;pin_at 181355 103 70;pin_at 181392 103 97;pin_at 181425 103 121];
 [pin_at 181960 102 772;pin_at 182012 103 10;pin_at 182070 103 43;pin_at 182113 103 73;pin_at 182148 103 100;pin_at 182184 103 124;pin_at 182223 103 145]].
Definition hit i j:=nth j (nth i hit_rows []) StateNextGrant.none.
Definition cmp_rows:=[
 [];
 [pin_at 177817 14 913];
 [pin_at 178455 14 947;pin_at 178493 14 948];
 [pin_at 179075 14 982;pin_at 179142 14 983;pin_at 179178 14 984];
 [pin_at 179756 14 1018;pin_at 179803 14 1019;pin_at 179869 14 1020;pin_at 179903 14 1021];
 [pin_at 180459 14 1055;pin_at 180508 14 1056;pin_at 180545 14 1057;pin_at 180614 14 1058;pin_at 180650 14 1059];
 [pin_at 181195 14 1093;pin_at 181243 14 1094;pin_at 181282 14 1095;pin_at 181350 14 1096;pin_at 181385 14 1097;pin_at 181421 14 1098];
 [pin_at 181955 15 32;pin_at 182008 15 33;pin_at 182060 15 34;pin_at 182111 15 35;pin_at 182145 15 36;pin_at 182179 15 37;pin_at 182218 15 38]].
Definition cmp i j:=nth j (nth i cmp_rows []) StateNextGrant.none.
Definition ls_rows:=[
 [pin_at 177589 102 230;pin_at 177600 102 231;pin_at 177611 102 232;pin_at 177625 102 233;pin_at 177640 102 234;pin_at 177654 102 235;pin_at 177666 102 236;pin_at 177681 102 237];
 [pin_at 178307 120 280;pin_at 178315 120 281;pin_at 178326 120 282;pin_at 178334 120 283;pin_at 178341 120 284;pin_at 178348 120 285;pin_at 178358 120 286;pin_at 178368 507 117];
 [pin_at 178916 120 352;pin_at 178922 120 353;pin_at 178929 120 354;pin_at 178941 120 355;pin_at 178947 120 356;pin_at 178950 120 357;pin_at 178952 507 139;pin_at 178962 507 120];
 [pin_at 179597 120 384;pin_at 179607 120 385;pin_at 179614 120 386;pin_at 179622 120 387;pin_at 179630 120 388;pin_at 179640 507 158;pin_at 179651 507 142;pin_at 179659 507 123];
 [pin_at 180309 120 401;pin_at 180316 120 402;pin_at 180324 120 403;pin_at 180332 120 404;pin_at 180341 507 174;pin_at 180352 507 161;pin_at 180360 507 145;pin_at 180367 507 126];
 [pin_at 181046 120 415;pin_at 181052 120 416;pin_at 181059 120 417;pin_at 181067 507 187;pin_at 181075 507 177;pin_at 181084 507 164;pin_at 181095 507 148;pin_at 181103 507 129];
 [pin_at 181805 120 426;pin_at 181811 120 427;pin_at 181818 507 197;pin_at 181829 507 190;pin_at 181837 507 180;pin_at 181845 507 167;pin_at 181853 507 151;pin_at 181864 507 132];
 [pin_at 182594 120 434;pin_at 182601 507 204;pin_at 182612 507 200;pin_at 182620 507 193;pin_at 182627 507 183;pin_at 182634 507 170;pin_at 182645 507 154;pin_at 182651 507 135]].
Definition ls i j:=nth j (nth i ls_rows []) StateNextGrant.none.
Definition acc_rows:=[
 [pin_at 177608 106 241;pin_at 177620 110 534;pin_at 177633 117 23;pin_at 177644 120 156;pin_at 177657 122 922;pin_at 177674 128 7;pin_at 177689 130 85];
 [pin_at 178322 123 593;pin_at 178330 129 47;pin_at 178338 130 481;pin_at 178345 132 745;pin_at 178353 134 55;pin_at 178365 156 951;pin_at 178372 509 105];
 [pin_at 178925 123 649;pin_at 178934 129 103;pin_at 178945 130 537;pin_at 178949 132 801;pin_at 178951 134 235;pin_at 178956 509 108;pin_at 178968 511 147];
 [pin_at 179613 123 665;pin_at 179621 129 116;pin_at 179628 130 547;pin_at 179636 132 808;pin_at 179648 509 111;pin_at 179655 511 150;pin_at 179662 513 223];
 [pin_at 180319 123 672;pin_at 180326 129 123;pin_at 180333 130 554;pin_at 180345 509 114;pin_at 180354 511 153;pin_at 180362 513 226;pin_at 180370 517 331];
 [pin_at 181058 123 679;pin_at 181066 129 130;pin_at 181073 509 117;pin_at 181081 511 156;pin_at 181092 513 229;pin_at 181099 517 334;pin_at 181106 519 153];
 [pin_at 181814 123 686;pin_at 181823 509 120;pin_at 181834 511 159;pin_at 181842 513 232;pin_at 181850 517 337;pin_at 181858 519 156;pin_at 181870 521 274];
 [pin_at 182605 509 123;pin_at 182614 511 162;pin_at 182622 513 235;pin_at 182630 517 340;pin_at 182639 519 159;pin_at 182649 521 277;pin_at 182653 523 196]].
Definition acc i j:=nth j (nth i acc_rows []) StateNextGrant.none.
Definition vec_rows:=[
 [pin_at 177536 66 37;pin_at 177529 15 288;pin_at 177528 0 474];
 [pin_at 178286 117 569;pin_at 178279 113 114;pin_at 178275 107 160];
 [pin_at 178888 117 621;pin_at 178886 114 4;pin_at 178881 107 239];
 [pin_at 179575 117 646;pin_at 179571 114 31;pin_at 179567 107 273];
 [pin_at 180286 117 656;pin_at 180281 114 40;pin_at 180279 107 304];
 [pin_at 181023 117 666;pin_at 181019 114 49;pin_at 181015 107 332];
 [pin_at 181781 117 676;pin_at 181779 114 58;pin_at 181774 107 357];
 [pin_at 182565 117 686;pin_at 182562 114 67;pin_at 182557 107 379]].
Definition vec i j:=nth j (nth i vec_rows []) StateNextGrant.none.
Definition producers:=[pin_at 177258 67 433;pin_at 177267 67 453;pin_at 177274 67 473;pin_at 177285 67 493;pin_at 177291 67 513;pin_at 177303 67 533;pin_at 177309 67 553].
Definition producer i:=nth i producers StateNextGrant.none.
Definition buses:=[
 (Zero 8);
 (Cat (Field 1 (MoveSample.pin (pin_at 177825 102 754) 1)) (Zero 7));
 (Cat (Field 1 (MoveSample.pin (pin_at 178459 102 757) 1)) (Cat (Field 1 (MoveSample.pin (pin_at 178498 102 793) 1)) (Zero 6)));
 (Cat (Cat (Field 1 (MoveSample.pin (pin_at 179085 102 760) 1)) (Field 1 (MoveSample.pin (pin_at 179148 102 796) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 179182 103 31) 1)) (Zero 5)));
 (Cat (Field 1 (MoveSample.pin (pin_at 179761 102 763) 1)) (Cat (Cat (Field 1 (MoveSample.pin (pin_at 179805 103 1) 1)) (Field 1 (MoveSample.pin (pin_at 179871 103 34) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 179907 103 64) 1)) (Zero 4))));
 (Cat (Cat (Field 1 (MoveSample.pin (pin_at 180464 102 766) 1)) (Field 1 (MoveSample.pin (pin_at 180516 103 4) 1))) (Cat (Cat (Field 1 (MoveSample.pin (pin_at 180554 103 37) 1)) (Field 1 (MoveSample.pin (pin_at 180619 103 67) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 180653 103 94) 1)) (Zero 3))));
 (Cat (Cat (Field 1 (MoveSample.pin (pin_at 181201 102 769) 1)) (Cat (Field 1 (MoveSample.pin (pin_at 181248 103 7) 1)) (Field 1 (MoveSample.pin (pin_at 181285 103 40) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (pin_at 181355 103 70) 1)) (Field 1 (MoveSample.pin (pin_at 181392 103 97) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 181425 103 121) 1)) (Zero 2))));
 (Cat (Cat (Cat (Field 1 (MoveSample.pin (pin_at 181960 102 772) 1)) (Field 1 (MoveSample.pin (pin_at 182012 103 10) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 182070 103 43) 1)) (Field 1 (MoveSample.pin (pin_at 182113 103 73) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (pin_at 182148 103 100) 1)) (Field 1 (MoveSample.pin (pin_at 182184 103 124) 1))) (Cat (Field 1 (MoveSample.pin (pin_at 182223 103 145) 1)) (Zero 1))))].
Definition bundle i:=nth i buses (Zero 8).
Definition control i:=StqFastTypeQBDMux.pin i 2.
Definition signal i:=StqFastTypeQBDMux.pin i 3.
Definition claim i j:=VExprBinOp VBinBAnd (op (producer j)) (op (cmp i j)).
Definition inv i:=VExprUniOp VUniNeg (RV.resize 8 (expr (bundle i))).
Definition inc8 i:=VExprBinOp VBinAdd (op (vec i 2)) (RV.lit 8 1).
Definition choose i:=VExprBinOp VBinBAnd (expr (bundle i)) (op (vec i 1)).
Definition any i:=VExprUniOp VUniOr (expr (bundle i)).
Definition data i k:=if Nat.ltb (7-k) i then op (StateNextFresh.origin (StateNextFresh.port (7-k))) else RV.lit 7 0.
Definition gate i k:=t (vec i 0) 8 (Z.of_nat k).
Definition leafarg i k:=land (data i k) (spread (tap_expr 1 (gate i k))).
Definition sum i k:=match k with O=>ls i O | S j=>acc i j end.
Definition merge i k:=lor (op (sum i k)) (op (ls i (S k))).
Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition eq_test f l:=ResultCheck.drives_b f (cvt l).
Definition test f i:=
 eq_test f (vec i 2) 8 (inv i) && eq_test f (vec i 1) 8 (inc8 i) &&
 eq_test f (vec i 0) 8 (choose i) && eq_test f (control i) 1 (any i) &&
 forallb (fun j=>eq_test f (hit i j) 1 (claim i j) && ResultCheck.atw_b f (cvt (cmp i j)) 1) (seq 0 i) &&
 forallb (fun k=>eq_test f (ls i k) 7 (leafarg i k)) (seq 0 8) &&
 forallb (fun k=>eq_test f (acc i k) 7 (merge i k)) (seq 0 7).
Definition ps:=[0;14;15;66;102;103;106;107;110;113;114;117;120;122;123;128;129;130;132;134;156;507;509;511;513;517;519;521;523]%nat.
Definition mask:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) ps) (seq 0 524).
Lemma cert:(let f:=ResultCheck.cache mask in forallb (test f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires i:(i<8)%nat ->
 drives (vec i 2) 8 (inv i) /\ drives (vec i 1) 8 (inc8 i) /\
 drives (vec i 0) 8 (choose i) /\ drives (control i) 1 (any i) /\
 (forall j,(j<i)%nat -> drives (hit i j) 1 (claim i j) /\ atwidth (cmp i j) 1) /\
 (forall k,(k<8)%nat -> drives (ls i k) 7 (leafarg i k)) /\
 (forall k,(k<7)%nat -> drives (acc i k) 7 (merge i k)).
Proof.
 intro I. pose proof cert as V. cbv zeta in V. apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold test in V. rewrite !andb_true_iff in V. destruct V as [[[[[[A B] C] D] E] F] G].
 refine (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
    (conj (ResultCheck.drives_ok _ _ _ _ C) (conj (ResultCheck.drives_ok _ _ _ _ D) (conj _ (conj _ _)))))).
 - intros j J. apply forallb_forall with (x:=j) in E;[|apply in_seq;lia].
   apply andb_true_iff in E as [U W]. exact (conj (ResultCheck.drives_ok _ _ _ _ U) (ResultCheck.atw_ok _ _ _ W)).
 - intros k K. apply forallb_forall with (x:=k) in F;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ F).
 - intros k K. apply forallb_forall with (x:=k) in G;[|apply in_seq;lia]. exact (ResultCheck.drives_ok _ _ _ _ G).
Qed.
End StqFastTypeQBDByPins.
