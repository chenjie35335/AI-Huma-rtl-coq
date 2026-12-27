From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutFrontRetired HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBHeldCover.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineRecovery HumaDutPipelineJoint HumaDutStqFastTypeQBHeldWaiting.
Module PipelineCoverage.
Theorem combined init env s k :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 PipelineJoint.local s k /\ StqFastTypeQBHeldWaiting.covers env s k.
Proof.
 intros L B. destruct (PipelineRecovery.path _ _ _ _ L B) as (c&D&G).
 destruct (StqFastTypeQBHeldCover.combined c init env s k L B
   (FrontRetired.pending _ _ _ _ L B) D G) as [R W].
 split;[|exact W]. intros q n u Q N U E Y.
 destruct (R q n u Q N U E Y) as (v&A&F&T).
 exists v. split;[exact A|]. intros _ _ _ p P. apply T;lia.
Qed.
End PipelineCoverage.
