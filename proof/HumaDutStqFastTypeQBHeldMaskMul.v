From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutCsrPathRowIssue.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBHeldLong.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskSlow HumaDutStqFastTypeQBHeldCover HumaDutNpcDeepLdIqLong.
Module StqFastTypeQBHeldMaskMul.
Import CsrPathRowIssue StqFastTypeQBHeldLong.
Theorem guard init env s j n u k :
 DutTrace.legal init env s j -> (n<128)%nat -> (u=O \/ u=2%nat) ->
 start s j n u k -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 NpcDeepLdIqLong.chrono s j u k -> StqFastTypeQBHeldCover.guard s j n k.
Proof.
 intros L N U T Fr B P [_ [[q [Q [G Z]]] Y]] p V Un _ _.
 refine (StqFastTypeQBHeldMaskSlow.safe init env s j n u k q p L N ltac:(lia) T Fr B P G Q _ Un).
 destruct U as [->| ->];cbn in Z,Y;lia.
Qed.
End StqFastTypeQBHeldMaskMul.
