From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutArb.
Import Arb.

From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutArbGate.

Module StqFastTypeQBWakeMulPick.
Import ExMulMask.
Definition mask e:=let two:=double 1 e in let four:=double 2 two in join 39 32 (join 7 4 (join 3 2 e two) four) (fill e).
Definition t0:=Cat (sub 16304 395 28 165 158 7) (sub 16304 395 28 165 38 32).
Definition t2:=Cat (sub 16623 439 474 165 158 7) (sub 16623 439 474 165 38 32).
Definition arm0 (b:bool):=if b then L 7309 511 166 else L 7297 511 165.
Definition arm2 (b:bool):=if b then L 7310 524 367 else L 7298 524 365.
Definition mux (b:bool):=if b then L 7311 525 289 else L 7299 525 287.
Definition any_ (b:bool):=if b then L 7312 524 368 else L 7300 524 366.
Definition x b:=gate 7289 (Z.b2z b).
Definition y b:=gate 7296 (Z.b2z b).
Lemma pins b:stage 39 mask (arm0 b) t0 (x b) /\ stage 39 mask (arm2 b) t2 (y b) /\
 drives (mux b) 39 (VExprBinOp VBinBOr (op (arm0 b)) (op (arm2 b))) /\
 atwidth (mux b) 39 /\ drives (any_ b) 1 (VExprUniOp VUniOr (join 2 1 (y b) (x b))).
Proof. destruct b;vm_compute;repeat split;auto;try discriminate. Qed.
Lemma expand39 d st:expand d st 39 mask.
Proof.
 intros e b T. pose proof (ArbGate.expand d st e b T) as V.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as Q.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) Q Q) as R.
 pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) T Q) as U.
 pose proof (join_value d st 3 4 _ _ _ _ ltac:(lia) ltac:(lia) U R) as W.
 pose proof (join_value d st 7 32 _ _ _ _ ltac:(lia) ltac:(lia) W V) as A.
 destruct b;exact A.
Qed.
Lemma reversed d st w l a b v : observed d st -> 0<w ->
 drives l w (VExprBinOp VBinBOr (op a) (op b)) ->
 Select.good d st w (op a) 0 -> Select.good d st w (op b) v -> Select.good d st w (op l) v.
Proof.
 intros H W T [_ Q] [X P]. split;[exact X|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[exact W|exact X|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite Q,P.
 change (Sret (HMapBits (szBOr (Build_SZ 0 w false) (Build_SZ v w false))) = value w v).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_l,!Z.mod_mod,(Z.mod_small _ _ X) by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
End StqFastTypeQBWakeMulPick.
