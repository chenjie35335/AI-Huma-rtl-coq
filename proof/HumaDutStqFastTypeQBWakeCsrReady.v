From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutCsrPathRowReady.

From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutReadRoute.
Module StqFastTypeQBWakeCsrReady.
Definition cancelled a := VExprBinOp VBinShr (RV.lit 128 0) (VExprBinOp VBinMul (op a) (RV.num 1)).
Lemma off d st a u : observed d st -> atwidth a 7 -> drives u 1 (cancelled a) ->
 PhysicalGuard.read d st (id u) false.
Proof.
 intros H V W.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ V)) as X.
 apply (compute _ _ H _ _ _ _ _ _ W).
 unfold ev,RV.resize,RV.cast,cancelled,op,node. cbn [evalExpr sfbits].
 unfold rd in X. rewrite X.
 change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ 1 32 false)
        (Build_SZ (Z.shiftr 0 (((word st (id a) mod 2^7) * 1) mod 2^32)) 128 false))
     (Build_SZ (2^1-1) 1 false))) = value 1 0).
 rewrite Z.shiftr_0_l. reflexivity.
Qed.
Section Run.
Context {d st:State} (H:observed d st).
Lemma operand1 : PhysicalGuard.read d st 17277 (flag st 237029).
Proof.
 pose proof (off _ _ (L 237019 849 1047) (L 17275 3 707) H ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as R.
 pose proof (CsrIrq.land _ _ H 17276 21 82 237016 17275 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237016 849 1044 ltac:(vm_compute;auto)) R) as V.
 rewrite andb_false_r in V.
 pose proof (CsrIrq.lor _ _ H 17277 68 516 237029 17276 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237029 849 1057 ltac:(vm_compute;auto)) V) as Y.
 now rewrite orb_false_r in Y.
Qed.
Lemma operand2 : PhysicalGuard.read d st 17280 (flag st 237030).
Proof.
 pose proof (off _ _ (L 237023 849 1051) (L 17278 3 708) H ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as R.
 pose proof (CsrIrq.land _ _ H 17279 21 83 237020 17278 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237020 849 1048 ltac:(vm_compute;auto)) R) as V.
 rewrite andb_false_r in V.
 pose proof (CsrIrq.lor _ _ H 17280 68 517 237030 17279 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237030 849 1058 ltac:(vm_compute;auto)) V) as Y.
 now rewrite orb_false_r in Y.
Qed.
Lemma operand3 : PhysicalGuard.read d st 17283 (flag st 237031).
Proof.
 pose proof (off _ _ (L 237025 849 1053) (L 17281 3 709) H ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as R.
 pose proof (CsrIrq.land _ _ H 17282 21 84 237024 17281 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237024 849 1052 ltac:(vm_compute;auto)) R) as V.
 rewrite andb_false_r in V.
 pose proof (CsrIrq.lor _ _ H 17283 68 518 237031 17282 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 237031 849 1059 ltac:(vm_compute;auto)) V) as Y.
 now rewrite orb_false_r in Y.
Qed.

Lemma ready : CsrPathRowReady.live st O=true ->
 flag st 237029=false -> flag st 237030=false -> flag st 237031=false ->
 flag st 17320=true.
Proof.
 intros V X Y Z.
 pose proof (RobGrant.logical_not _ _ H 17314 103 176 17277 _ ltac:(vm_compute;reflexivity) operand1) as P.
 pose proof (RobGrant.logical_not _ _ H 17317 103 177 17280 _ ltac:(vm_compute;reflexivity) operand2) as Q.
 pose proof (RobGrant.logical_not _ _ H 17319 103 178 17283 _ ltac:(vm_compute;reflexivity) operand3) as R.
 pose proof (CsrIrq.land _ _ H 17316 107 403 237028 17314 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 237028 849 1056 ltac:(vm_compute;auto)) P) as A.
 pose proof (CsrIrq.land _ _ H 17318 114 79 17316 17317 _ _ ltac:(vm_compute;reflexivity) A Q) as B.
 pose proof (CsrIrq.land _ _ H 17320 117 698 17318 17319 _ _ ltac:(vm_compute;reflexivity) B R) as C.
 change (flag st 237028=true) in V. rewrite V,X,Y,Z in C.
 exact (ReadRoute.bit_value _ _ _ _ C).
Qed.
End Run.
End StqFastTypeQBWakeCsrReady.
