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
Module StqFastTypeQBFwdTight.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDProducer
 StqFastTypeQBFwdRoute StqFastTypeQBFwdTime StqDataVersion.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall m h, StqFastTypeQBDReadAt.origin env s a b m h ->
  CsrPathIqVersion.linked env s j i r h b) /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   StqFastTypeQBFwdFree.selected (fst(s k)) (snd v) /\ window s k (snd v) (fst v)).

Theorem relax init env s j i x :
 DutTrace.legal init env s j -> inputs env s j i x -> StqFastTypeQBFwdControl.inputs env s j i x.
Proof.
 intros L Y Z a b B. destruct (Y Z a b B) as [Q W]. split;[exact Q|].
 intros k p K NZ. destruct (W k p K NZ) as [D U]. split;[|exact U].
 pose proof (proj1 K) as T.
 destruct (proj1 (proj2 (proj1 (proj1 B))) k ltac:(lia)) as [R [F _]].
 destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ k L ltac:(lia))) as [d H].
 exact (StqFastTypeQBFwdFree.reduce _ _ _ H F D).
Qed.
Theorem reduce init env s j i x :
 DutTrace.legal init env s j -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> inputs env s j i x -> StqFastTypeQBFReplay.data env s j i x.
Proof.
 intros L E I Y. exact (StqFastTypeQBFwdControl.reduce _ _ _ _ _ _ L E I (relax _ _ _ _ _ _ L Y)).
Qed.
End StqFastTypeQBFwdTight.
