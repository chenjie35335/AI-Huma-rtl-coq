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
Module StqFastTypeQBFwdControl.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDProducer
 StqFastTypeQBFwdRoute StqFastTypeQBFwdTime StqDataVersion.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall m h, StqFastTypeQBDReadAt.origin env s a b m h ->
  CsrPathIqVersion.linked env s j i r h b) /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   eligible (fst(s k)) (snd v) /\ window s k (snd v) (fst v)).
Theorem reduce init env s j i x :
 DutTrace.legal init env s j -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> inputs env s j i x -> StqFastTypeQBFReplay.data env s j i x.
Proof.
 intros L E I Y. left. intros a b m h B O Z.
 destruct (Y Z a b B) as [Q W]. split.
 - pose proof (bitSlice_bounds 20 25 x) as R. change (0<=bitSlice x 20 25<32) in R.
   pose proof (proj1 (proj2 O)) as P. pose proof (proj1 (proj1 (proj1 B))) as A.
   unfold rs2. rewrite (proj2 (Z.eqb_neq _ _) Z).
   exact (CsrPathIqVersion.sound init env s j i (bitSlice x 20 25) h b L (proj1 (proj2 E))
      ltac:(lia) ltac:(lia) ltac:(lia) (Q _ _ O)).
 - intros k p K NZ. destruct (W k p K NZ) as [D U].
   pose proof (proj1 K) as T.
   destruct (StqFastTypeQBDProducer.active _ _ _ _ _ _ _ k x L E B T) as [H A].
   destruct (proj1 (proj2 (proj1 (proj1 B))) k ltac:(lia)) as [R [F _]].
   pose proof (WbRobCommit.running _ _ _ _ (StqDataTag.prefix _ _ _ _ k L ltac:(lia)) R) as G.
   pose proof (proj2 (StqFastTypeQBDProducer.time (fst(s j)) j i x)) as J.
   exact (StqFastTypeQBFwdTime.transfer _ _ _ _ _ _ _
    (StqDataTag.prefix _ _ _ _ _ L J) H NZ A G F D U).
Qed.
End StqFastTypeQBFwdControl.
