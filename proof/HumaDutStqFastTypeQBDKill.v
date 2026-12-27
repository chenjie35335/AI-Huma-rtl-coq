From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBDFf.

Module StqFastTypeQBDKill.
Import ReadZero.
Definition tap i:=Tap 31457 16 (Some (Z.of_nat i)) 510 1004.
Definition held i:=StqFastTypeQBDFf.keep (StqFastTypeQBDFf.state i).
Lemma circuit i : (i<16)%nat ->
 drives (held i) 1 (VExprUniOp VUniNot (tap_expr 1 (tap i))).
Proof. intro I. do 16 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma blocked d st i : observed d st -> (i<16)%nat ->
 Z.testbit (word st 31457) (Z.of_nat i)=true ->
 flag st (id (held i))=false.
Proof.
 intros H I T.
 pose proof (proj2 (good_tap d st H 1 (tap i) ltac:(lia)
  ltac:(split;[vm_compute;auto|change (0<=Z.of_nat i /\ Z.of_nat i+1<=16 /\ 32<2^32);lia]))) as A.
 assert (V:pick st 1 (tap i)=1).
 { apply Z.eqb_eq. change ((bitSlice (word st 31457) (Z.of_nat i) (Z.of_nat i+1)=?1)=true).
   rewrite Reclaim.extract by lia. exact T. }
 rewrite V in A.
 assert (D:PhysicalGuard.read d st (id (held i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ (circuit i I)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ D).
Qed.
End StqFastTypeQBDKill.
