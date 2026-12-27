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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutMatchPath HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBOrigin.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutStqDataVersion
 HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBDClosed.
From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDMux HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldValue
 HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBFProducer
 HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain HumaDutMatchReplay HumaDutCsrPathIqVersion
 HumaDutStqDataTag HumaDutStqFastTypeQBDTag HumaDutStqDataProducer HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldControl HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldDiv HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBFwdRoute
 HumaDutStqFastGate HumaDutStqDataMerge HumaDutExDiv HumaDutExDivWin.
From Huma Require Import HumaDutStqFastTypeQBPaidResident
 HumaDutCsrPathIqDependency HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutFrame HumaDutRobDoneSpan HumaDutRobDonePhysical HumaDutRobDonePort HumaDutWbRobRetained
 HumaDutRobDoneCursor HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutFrontRetired HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutStqFastTypeQBHeldOnceWindow HumaDutNpcDeepTagUnited.
From Huma Require Import HumaDutPipelineVersion.
From Huma Require Import HumaDutStqFastTypeQBHeldRespond HumaDutStqFastTypeQBHeldDelivery HumaDutStqFastTypeQBHeldSlow HumaDutStqFastTypeQBHeldIssued HumaDutPipelineJoint HumaDutPipelinePending.
Module PipelineSource.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBHeldTime.
Lemma sampled init env s j i a b r h :
 DutTrace.legal init env s j -> (i<8)%nat ->
 span env s j i a b -> StqFastTypeQBDReadAt.origin env s a b r h ->
 CsrPathIqVersionWriter.writer env s j i h b.
Proof.
 intros L I [[(T&U&A) (D&B&V&_)] _] [_ W].
 destruct a as [|t];[pose proof (proj1 W);lia|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 assert (N:(RobPhysical.index (fst(s j)) i<128)%nat).
 { destruct j;[lia|]. exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)). }
 exists t,r. split;[|exact W]. split;[exact (conj T (conj D A))|].
 exact (conj B (StqFastTypeQBPaidResident.extract _ _ _ _ H N D V)).
Qed.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   ((PipelineJoint.pending env s k (snd v) (fst v) \/ PipelinePending.pending env s k (snd v) (fst v)) \/ StqFastTypeQBHeldIssued.pending env s k (snd v) (fst v) \/ StqFastTypeQBHeldSlow.pending env s k (snd v) (fst v) \/ StqFastTypeQBHeldDelivery.pending env s k (snd v) (fst v) \/ StqFastTypeQBHeldRespond.pending env s k (snd v) (fst v) \/
    StqFastTypeQBHeldOnceWindow.source env s k (snd v) (fst v)) /\ StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v)).



Theorem reduce init env s j i x :
 DutTrace.legal init env s j -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s j -> inputs env s j i x -> StqFastTypeQBHeldControl.inputs env s j i x.
Proof.
 intros L E I N Y Z a b B. split.
 2:{ intros k p V NZ. destruct (Y Z a b B k p V NZ) as [W Q]. split;[|exact Q].
     pose proof (proj1 V) as T. pose proof (time (fst(s j)) j i x) as J.
     destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ L B) as (r&h&_&A&_).
     pose proof (proj1 A) as M.
     pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N
       (FrontRetired.pending _ _ _ _ L N))) as D.
     refine (StqFastTypeQBHeldOnceWindow.resolve _ _ _ k _ _
       (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) _ ltac:(lia) NZ _ Q _).
     - intros t F. apply D;lia.
     - intros t F. destruct (proj1 (proj2 (proj1 (proj1 B))) t ltac:(lia)) as [U [G _]].
       exact (conj U G).
     - destruct W as [[W|W]|[W|[W|[W|[W|W]]]]].
       + exact (PipelineJoint.reduce _ _ _ k _ _
           (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) (PipelineJoint.plain _ _ _ N (proj2 J)) NZ W).
       + exact (PipelinePending.store _ _ _ k _ _
           (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) (PipelineJoint.plain _ _ _ N (proj2 J)) NZ W).
       + exact (StqFastTypeQBHeldIssued.reduce _ _ _ k _ _
           (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) NZ W).
       + exact (StqFastTypeQBHeldSlow.reduce _ _ _ k _ _
           (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) NZ W).
       + exact (StqFastTypeQBHeldDelivery.reduce _ _ _ k _ _
           (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) NZ W).
       + exact (StqFastTypeQBHeldRespond.reduce _ _ _ k _ _
         (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) NZ W).
       + exact W. }
 intros r h W.
 pose proof (bitSlice_bounds 20 25 x) as R. change (0<=bitSlice x 20 25<32) in R.
 exact (PipelineVersion.linked init env s j i (bitSlice x 20 25) h b L E I N ltac:(lia)
   (sampled _ _ _ _ _ _ _ _ _ L I B W)).
Qed.
End PipelineSource.
