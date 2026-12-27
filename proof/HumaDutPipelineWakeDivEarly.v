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

From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout
 HumaDutStqFastTypeQPlain HumaDutFrame.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan.
From Huma Require Import HumaDutPipelineRecovery HumaDutFrontRetired HumaDutNpcDeepLdIqTicket
 HumaDutStqFastTypeQBHeldCover HumaDutPipelineDivideClass HumaDutPipelineWakeDivDelay
 HumaDutPipelineWakeDivIssue HumaDutStqWrite.
Module PipelineWakeDivEarly.
Import WbRobRetained Bus.
Lemma singular init env s k p n u :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (p<k<=p+16)%nat -> (n<128)%nat -> PipelineWakeDivIssue.accepted (fst(s p)) u ->
 StqFastTypeQBHeldSpan.singular s k n u p.
Proof.
 intros L B K N [U [_ [Code _]]] r R E Y Own.
 destruct (PipelineRecovery.ticket _ _ _ _ L B) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k L B
  (FrontRetired.pending _ _ _ _ L B) Launch Guard) as History.
 assert (A:(u<6)%nat) by lia.
 destruct (History r n u ltac:(lia) N A E Y) as (q&CT&_&_&_&Em).
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ r L ltac:(lia)) N Em Own) as [-> _].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 assert (C:StqWrite.cut (word (fst(s p)) (GprIqLayout.arg u)) 0 5=15)
  by (destruct U as [->| ->];exact Code).
 destruct (PipelineDivideClass.divide _ _ _ _ _ _ H A C CT) as [_ [D G]].
 pose proof (PipelineWakeDivDelay.delayed _ _ _ _ _ _ (prefix _ _ _ _ (S r) L ltac:(lia)) U D G). lia.
Qed.
End PipelineWakeDivEarly.
