From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitFast.
From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutGprIqStage.

Module StqFastTypeQBHeldIntTagBits.
Import ReadZero GprIqStage.
Definition gate a:=VExprBinOp VBinBAnd (tap_expr 32 a) (node 53181).
Definition deps i:=t (GprIqStage.source (cell i)) 165 38.
Definition check f i:=GprPermitFast.drives_b f (flags32 (cell i)) 32 (gate (deps i)).
Lemma cert : let f:=WbRobMask.cache [777]%nat in forallb (check f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i : (i<64)%nat -> drives (flags32 (cell i)) 32 (gate (deps i)).
Proof.
 intros I. exact (GprPositiveMask.extract _ _ _ _ (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 64 0 i) ltac:(lia)))).
Qed.
End StqFastTypeQBHeldIntTagBits.
