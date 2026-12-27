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
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteDcl.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.
From Huma Require Import HumaDutPipelineWriteAgain.
From Huma Require Import HumaDutPipelineWriteInput HumaDutPipelineWriteHold.

From Huma Require Import HumaDutPipelineWriteHistory HumaDutWbRobRetained.
Module PipelineWritePower.
Import PipelineWriteHistory.
Lemma slot init env s k i:
 DutTrace.legal init env s (S k) -> (14<=i<18)%nat -> busy (fst(s(S k))) i=true ->
 MatchDecodeBus.powered (env k)=true.
Proof.
 intros L I B. destruct PipelineWriteValid.layout as (_&_&_&_&_&_&M&N&C&_).
 exact (proj1 (proj2 (clocked _ _ _ _ i _ _ (ReadZero.L 178569 818 722) L I C N (width_of _ _ _ M) B))).
Qed.
Lemma powered init env s k j i q:
 DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s j)) q i ->
 trail s i q (S k) j -> MatchDecodeBus.powered (env k)=true.
Proof.
 intros L I E [T [_ W]].
 destruct (Nat.eq_dec (S k) j) as [Y|Y].
 - subst j. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   exact (slot _ _ _ _ _ L I (PipelineWriteAgain.active _ _ _ H I
     (proj1 (PipelineWritePort.previous _ _ _ _ _ _ L I E)))).
 - pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as P.
   destruct (W (S k) ltac:(lia)) as [[B _]|[_ [B _]]].
   + exact (proj1 (proj2 (PipelineWriteInput.queued _ _ _ _ _ _ P I
       (proj1 (PipelineWriteHold.verify i I)) B))).
   + exact (slot _ _ _ _ _ P I B).
Qed.
End PipelineWritePower.
