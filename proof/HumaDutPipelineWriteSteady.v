From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteHold.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutWbRobRetained HumaDutPipelineWritePower.
Module PipelineWriteSteady.
Import PipelineWriteHistory.
Theorem supply init env s j i k u q:
 DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i ->
 trail s i q k j -> (k<=S u<=j)%nat -> MatchDecodeBus.powered (env u)=true.
Proof.
 intros L I E [_ [_ W]] T. destruct (Nat.eq_dec (S u) j) as [Y|Y].
 - subst j. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   exact (PipelineWritePower.slot _ _ _ _ _ L I (PipelineWriteAgain.active _ _ _ H I
     (proj1 (PipelineWritePort.previous _ _ _ _ _ _ L I E)))).
 - pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as P.
   destruct (W (S u) ltac:(lia)) as [[B _]|[_ [B _]]].
   + exact (proj1 (proj2 (PipelineWriteInput.queued _ _ _ _ _ _ P I
       (proj1 (PipelineWriteHold.verify i I)) B))).
   + exact (PipelineWritePower.slot _ _ _ _ _ P I B).
Qed.
End PipelineWriteSteady.
