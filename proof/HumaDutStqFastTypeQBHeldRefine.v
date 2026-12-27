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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate.
Import StqWrite.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataIssue
 HumaDutStqFastTypeQBStdNormal HumaDutStqStaFields HumaDutStqDataHistory HumaDutStqDataIssue
 HumaDutStqFastCombined.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes .
From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBStdNormal HumaDutStqFastTypeQBPayloadFinal.
From Huma Require Import HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadReady.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBDClosed.
From Huma Require Import HumaDutStqFastTypeQBStdControl.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBSingleFinal
 HumaDutStqFastTypeQBStdControl HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastCombined
 HumaDutStqDataResolve HumaDutStqDataHistory HumaDutMemStep HumaDutStqDataIssue HumaDutStqHistory
 HumaDutStqUpdate HumaDutStqStaStage HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFProducer HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBFPresent HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBDFinal.

From Huma Require Import HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBFwdTime
 HumaDutStqFastTypeQBFwdRoute HumaDutCsrPathIqVersion HumaDutStqDataVersion HumaDutStqDataTag
 HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQBFwdControl HumaDutStqFastTypeQBFwdFree HumaDutFrame.

From Huma Require Import HumaDutStqFastTypeQBHeldControl HumaDutStqFastTypeQBHeldReplay
 HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBFwdTight.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
Module StqFastTypeQBHeldRefine.
Import StqFastTypeQBFwdRoute StqFastTypeQBFwdTime StqFastTypeQBHeldTime.
Lemma unique s k a t : window s k a t -> once s k a t.
Proof.
 intros [A B]. split;[|intros G; exact (proj2 (B G))].
 intros p M V. destruct (A p M V) as [-> F].
 split;[exact F|]. split;[exact (proj1 (B F))|].
 intros q Q Z. pose proof (proj1 (A q ltac:(lia) Z)). lia.
Qed.
Theorem reduce env s j i x :
 StqFastTypeQBFwdTight.inputs env s j i x -> StqFastTypeQBHeldControl.inputs env s j i x.
Proof.
 intros G R a b B. destruct (G R a b B) as [D U]. split;[exact D|].
 intros k p K NZ. destruct (U k p K NZ) as [P W]. split;[exact (unique _ _ _ _ W)|].
 apply StqFastTypeQBHeldWideTime.prior.
 intros n N E. exists k.
 pose proof (proj1 K) as M.
 pose proof (proj1 (StqFastTypeQBDProducer.time (fst(s j)) j i x)) as V.
 split;[lia|]. split;[exact (P _ N E)|]. split;[intros;lia|intros;lia].
Qed.
End StqFastTypeQBHeldRefine.
