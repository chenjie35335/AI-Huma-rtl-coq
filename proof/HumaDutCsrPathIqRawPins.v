From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutMatchTree.

From Huma Require Import HumaDutStateNextGrant.

From Huma Require Import HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap.
From Huma Require Import HumaDutMoveSample.
Import MatchTree.

From Huma Require Import HumaDutResultCheck.
From Huma Require Import HumaDutCsrPathWawPins HumaDutSpecMap HumaDutMoveTree.
Module CsrPathIqRawPins.
Import MatchTree.
Local Definition pin_at (k p i:Z) := ReadZero.L k (Z.to_nat p) (Z.to_nat i).
Definition w_rows:=[
 [pin_at 182959 270 315;pin_at 256322 863 240;pin_at 177740 269 196;pin_at 177547 0 475;pin_at 177689 130 85;pin_at 204078 268 350];
 [pin_at 182983 513 216;pin_at 256351 863 269;pin_at 178409 511 143;pin_at 178156 107 159;pin_at 178238 509 104;pin_at 204177 268 352];
 [pin_at 182990 517 324;pin_at 256380 863 298;pin_at 179022 513 219;pin_at 178768 107 238;pin_at 178843 511 146;pin_at 204277 268 354];
 [pin_at 183016 519 146;pin_at 256409 863 327;pin_at 179688 517 327;pin_at 179425 107 272;pin_at 179531 513 222;pin_at 204384 268 356];
 [pin_at 183041 521 267;pin_at 256438 863 356;pin_at 180412 519 149;pin_at 180129 107 303;pin_at 180243 517 330;pin_at 204489 268 358];
 [pin_at 183069 523 189;pin_at 256467 863 385;pin_at 181146 521 270;pin_at 180861 107 331;pin_at 180979 519 152;pin_at 204593 268 360];
 [pin_at 183097 524 352;pin_at 256496 863 414;pin_at 181903 523 192;pin_at 181629 107 356;pin_at 181739 521 273;pin_at 204694 268 362];
 [pin_at 183116 525 269;pin_at 256525 863 443;pin_at 182694 524 355;pin_at 182428 107 378;pin_at 182523 523 195;pin_at 204798 268 364]].
Definition w i j:=nth j (nth i w_rows []) StateNextGrant.none.
Definition hit_rows:=[
 [];
 [pin_at 177804 102 753];
 [pin_at 178449 102 756;pin_at 178487 102 792];
 [pin_at 179069 102 759;pin_at 179136 102 795;pin_at 179171 103 30];
 [pin_at 179745 102 762;pin_at 179794 103 0;pin_at 179856 103 33;pin_at 179897 103 63];
 [pin_at 180448 102 765;pin_at 180496 103 3;pin_at 180541 103 36;pin_at 180607 103 66;pin_at 180643 103 93];
 [pin_at 181180 102 768;pin_at 181232 103 6;pin_at 181279 103 39;pin_at 181345 103 69;pin_at 181379 103 96;pin_at 181414 103 120];
 [pin_at 181949 102 771;pin_at 181999 103 9;pin_at 182042 103 42;pin_at 182104 103 72;pin_at 182139 103 99;pin_at 182172 103 123;pin_at 182211 103 144]].
Definition hit i j:=nth j (nth i hit_rows []) StateNextGrant.none.
Definition cmp_rows:=[
 [];
 [pin_at 177798 2 506];
 [pin_at 178445 2 723;pin_at 178483 2 724];
 [pin_at 179068 2 946;pin_at 179133 2 947;pin_at 179169 2 948];
 [pin_at 179739 2 1175;pin_at 179790 2 1176;pin_at 179846 2 1177;pin_at 179892 2 1178];
 [pin_at 180440 3 10;pin_at 180491 3 11;pin_at 180538 3 12;pin_at 180605 3 13;pin_at 180638 3 14];
 [pin_at 181173 3 251;pin_at 181225 3 252;pin_at 181275 3 253;pin_at 181338 3 254;pin_at 181376 3 255;pin_at 181412 3 256];
 [pin_at 181944 3 498;pin_at 181995 3 499;pin_at 182032 3 500;pin_at 182099 3 501;pin_at 182133 3 502;pin_at 182169 3 503;pin_at 182209 3 504]].
Definition cmp i j:=nth j (nth i cmp_rows []) StateNextGrant.none.
Definition bundle i:=match i with
 | 0%nat=>(Zero 8)
 | 1%nat=>(Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Zero 7))
 | 2%nat=>(Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Zero 6)))
 | 3%nat=>(Cat (Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Field 1 (MoveSample.pin (hit i 1) 1))) (Cat (Field 1 (MoveSample.pin (hit i 2) 1)) (Zero 5)))
 | 4%nat=>(Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Cat (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Zero 4))))
 | 5%nat=>(Cat (Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Field 1 (MoveSample.pin (hit i 1) 1))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 2) 1)) (Field 1 (MoveSample.pin (hit i 3) 1))) (Cat (Field 1 (MoveSample.pin (hit i 4) 1)) (Zero 3))))
 | 6%nat=>(Cat (Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 2) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Field 1 (MoveSample.pin (hit i 4) 1))) (Cat (Field 1 (MoveSample.pin (hit i 5) 1)) (Zero 2))))
 | 7%nat=>(Cat (Cat (Cat (Field 1 (MoveSample.pin (hit i 0) 1)) (Field 1 (MoveSample.pin (hit i 1) 1))) (Cat (Field 1 (MoveSample.pin (hit i 2) 1)) (Field 1 (MoveSample.pin (hit i 3) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 4) 1)) (Field 1 (MoveSample.pin (hit i 5) 1))) (Cat (Field 1 (MoveSample.pin (hit i 6) 1)) (Zero 1))))
 | _=>Zero 8 end.
Definition ps:=[0;2;3;102;103;107;130;268;269;270;509;511;513;517;519;521;523;524;525;863]%nat.
Definition control i:=w i 3%nat.
Definition claim i j:=VExprBinOp VBinBAnd (op (CsrPathWawPins.producer j)) (op (cmp i j)).
Definition same i j:=VExprBinOp VBinEq (op (MoveTree.addr i)) (op (SpecMap.dest j)).
Definition any i:=VExprUniOp VUniOr (expr (bundle i)).
Definition outer i:=VExprCond (op (w i 1)) (RV.lit 7 0) (op (w i 2)).
Definition inner i:=VExprCond (op (control i)) (op (w i 4)) (op (w i 5)).
Definition eq_test:=CsrPathWawPins.eq_test.
Definition audit f i:=
 eq_test f (w i 0) 7 (outer i) && eq_test f (w i 2) 7 (inner i) &&
 eq_test f (control i) 1 (any i) &&
 forallb (fun j=>eq_test f (hit i j) 1 (claim i j) && eq_test f (cmp i j) 1 (same i j)) (seq 0 i).
Definition mask:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) ps) (seq 0 864).
Lemma cert:let f:=ResultCheck.cache mask in forallb (audit f) (seq 0 8)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma wires i:(i<8)%nat ->
 drives (w i 0) 7 (outer i) /\ drives (w i 2) 7 (inner i) /\ drives (control i) 1 (any i) /\
 (forall j,(j<i)%nat -> drives (hit i j) 1 (claim i j) /\ drives (cmp i j) 1 (same i j)).
Proof.
 intro I. pose proof cert as V. cbv zeta in V. apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold audit in V. rewrite !andb_true_iff in V. destruct V as [[[A B] C] D].
 refine (conj (ResultCheck.drives_ok _ _ _ _ A) (conj (ResultCheck.drives_ok _ _ _ _ B)
    (conj (ResultCheck.drives_ok _ _ _ _ C) _))).
 intros j J. apply forallb_forall with (x:=j) in D;[|apply in_seq;lia].
 apply andb_true_iff in D as [U W]. exact (conj (ResultCheck.drives_ok _ _ _ _ U) (ResultCheck.drives_ok _ _ _ _ W)).
Qed.
End CsrPathIqRawPins.
