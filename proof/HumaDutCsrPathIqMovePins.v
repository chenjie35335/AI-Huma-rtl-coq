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
From Huma Require Import HumaDutStore HumaDutBus HumaDutMoveGate HumaDutStateNextFresh HumaDutCsrPathSnapPins.
Import NativeStore Bus.
Module CsrPathIqMovePins.
Definition ctrl i:=nth i [L 170312 0 472;L 170808 106 148;L 171422 106 149;L 171930 106 150;L 172493 106 151;L 173121 106 152;L 173785 106 153;L 174872 106 154] StateNextGrant.none.
Definition gate j:=nth j [L 173843 64 26;L 173880 64 27;L 173920 64 28;L 173960 64 29;L 173998 64 30;L 174039 64 31;L 174077 64 32] StateNextGrant.none.
Definition inv j:=nth j [L 173835 2 329;L 173875 2 541;L 173913 2 759;L 173952 2 983;L 173991 2 1213;L 174032 3 49;L 174070 3 291] StateNextGrant.none.
Definition hit_rows:=[
[];
[L 170344 102 22];
[L 170841 102 23;L 170862 102 29];
[L 171438 102 24;L 171455 102 30;L 171476 102 35];
[L 171962 102 25;L 171985 102 31;L 172002 102 36;L 172020 102 40];
[L 172532 102 26;L 172552 102 32;L 172572 102 37;L 172592 102 41;L 172613 102 44];
[L 173202 102 27;L 173254 102 33;L 173293 102 38;L 173302 102 42;L 173326 102 45;L 173342 102 47];
[L 173856 102 28;L 173895 102 34;L 173934 102 39;L 173973 102 43;L 174013 102 46;L 174052 102 48;L 174092 102 49]].
Definition cmp_rows:=[
[];
[L 170340 2 505];
[L 170838 2 721;L 170858 2 722];
[L 171436 2 943;L 171451 2 944;L 171471 2 945];
[L 171958 2 1171;L 171976 2 1172;L 171998 2 1173;L 172016 2 1174];
[L 172529 3 5;L 172549 3 6;L 172569 3 7;L 172589 3 8;L 172610 3 9];
[L 173197 3 245;L 173248 3 246;L 173282 3 247;L 173301 3 248;L 173322 3 249;L 173331 3 250];
[L 173848 3 491;L 173887 3 492;L 173926 3 493;L 173965 3 494;L 174005 3 495;L 174044 3 496;L 174085 3 497]].
Definition hit i j:=nth j (nth i hit_rows []) StateNextGrant.none.
Definition cmp i j:=nth j (nth i cmp_rows []) StateNextGrant.none.
Definition bundle i:=match i with
 | 0%nat=>(Zero 8)
 | 1%nat=>(Cat (Zero 7) (Field 1 (MoveSample.pin (hit i 0) 1)))
 | 2%nat=>(Cat (Zero 6) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1))))
 | 3%nat=>(Cat (Cat (Zero 5) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1))))
 | 4%nat=>(Cat (Zero 4) (Cat (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1)))))
 | 5%nat=>(Cat (Cat (Zero 3) (Field 1 (MoveSample.pin (hit i 4) 1))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1)))))
 | 6%nat=>(Cat (Cat (Zero 2) (Cat (Field 1 (MoveSample.pin (hit i 5) 1)) (Field 1 (MoveSample.pin (hit i 4) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1)))))
 | 7%nat=>(Cat (Cat (Cat (Zero 1) (Field 1 (MoveSample.pin (hit i 6) 1))) (Cat (Field 1 (MoveSample.pin (hit i 5) 1)) (Field 1 (MoveSample.pin (hit i 4) 1)))) (Cat (Cat (Field 1 (MoveSample.pin (hit i 3) 1)) (Field 1 (MoveSample.pin (hit i 2) 1))) (Cat (Field 1 (MoveSample.pin (hit i 1) 1)) (Field 1 (MoveSample.pin (hit i 0) 1)))))
 | _=>Zero 8 end.
Definition no_fp j:=VExprUniOp VUniNeg (RV.resize 1 (op (StateNextFresh.fp (StateNextFresh.port j)))).
Definition valid j:=VExprBinOp VBinBAnd (tap_expr 1 (Tap 169648 7 (Some (Z.of_nat j)) 15 80)) (op (inv j)).
Definition claim i j:=VExprBinOp VBinBAnd (op (gate j)) (op (cmp i j)).
Definition same i j:=VExprBinOp VBinEq (op (SpecMap.dest j)) (op (MoveTree.addr i)).
Definition any i:=VExprUniOp VUniOr (expr (bundle i)).
Definition reject i:=VExprUniOp VUniNeg (RV.resize 1 (op (ctrl i))).
Definition eq_test:=CsrPathSnapPins.eq_test.
Definition audit f i:=eq_test f (MoveGate.pin i 14) 1 (reject i) && eq_test f (ctrl i) 1 (any i) &&
 forallb (fun j=>eq_test f (hit i j) 1 (claim i j) && eq_test f (cmp i j) 1 (same i j)
  && eq_test f (gate j) 1 (valid j) && eq_test f (inv j) 1 (no_fp j)) (seq 0 i).
Definition mask:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) [0;2;3;15;64;102;106;110]%nat) (seq 0 111).
Lemma cert:let f:=ResultCheck.cache mask in forallb (audit f) (seq 0 8)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma wires i:(i<8)%nat ->
 drives (MoveGate.pin i 14) 1 (reject i) /\ drives (ctrl i) 1 (any i) /\
 (forall j,(j<i)%nat -> drives (hit i j) 1 (claim i j) /\ drives (cmp i j) 1 (same i j) /\
 drives (gate j) 1 (valid j) /\ drives (inv j) 1 (no_fp j)).
Proof.
 intro I. pose proof cert as V. cbv zeta in V. apply forallb_forall with (x:=i) in V;[|apply in_seq;lia].
 unfold audit in V. rewrite !andb_true_iff in V. destruct V as [[A B] D].
 refine (conj (CsrPathSnapPins.wired _ _ _ _ A) (conj (CsrPathSnapPins.wired _ _ _ _ B) _)).
 intros j J. apply forallb_forall with (x:=j) in D;[|apply in_seq;lia].
 rewrite !andb_true_iff in D. destruct D as [[[U W] X] Y].
 exact (conj (CsrPathSnapPins.wired _ _ _ _ U) (conj (CsrPathSnapPins.wired _ _ _ _ W)
 (conj (CsrPathSnapPins.wired _ _ _ _ X) (CsrPathSnapPins.wired _ _ _ _ Y)))).
Qed.
End CsrPathIqMovePins.
