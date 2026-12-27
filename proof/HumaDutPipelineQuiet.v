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
From Huma Require Import HumaDutEdge HumaDutPipelineSource HumaDutStqFastTypeQBHeldQuiet
 HumaDutStqFastTypeQBHeldAccount HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot
 HumaDutStqFastTypeQBHeldOnceOrigin HumaDutStateNextProducer HumaDutStqFastTypeQBDClosed.
Module PipelineQuiet.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBHeldTime StqFastTypeQBHeldAccount StqFastTypeQBHeldOnceEdge
 StqFastTypeQBHeldOnceSlot StqFastTypeQBHeldOnceOrigin StateNextProducer.
Definition window env s k a t :=
 (seed s k a \/ startup env s k a) /\
 (forall p,(Nat.pred k<=p<t)%nat -> memory (fst(s p)) a) /\
 (forall p n,(Nat.pred k<=p<=S k /\ p<t)%nat -> has (fst(s k)) a n ->
  forall z,~mem_result (fst(s p)) n a z).
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> StqFastTypeQPlain.no_atomic s (S j) /\
 forall a b,span env s j i a b ->
 forall k p,last (std s j i) a j k p -> snd v<>0 ->
 ((a<k)%nat \/ StqFastTypeQBDClosed.prior_safe env s j i) /\
 window env s k (snd v) (fst v) /\ StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v).
Theorem reduce init env s j i x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> inputs env s j i x -> PipelineSource.inputs env s j i x.
Proof.
 intros L E I D NZ a b B k p V R.
 destruct (D NZ) as [N W]. destruct (W a b B k p V R) as [K [[S0 M] Q]].
 split;[left;right|exact Q]. split;[exact S0|]. split;[|exact M].
 apply (StqFastTypeQBHeldQuiet.quiet init env s j i a b k x L E I N B).
 destruct K as [K|K];[exact K|].
 exact (StqFastTypeQBHeldQuiet.later init env s j i a b k p (DutEdge.previous _ _ _ _ L)
   (PipelineJoint.plain s _ j N ltac:(lia)) K B V).
Qed.
End PipelineQuiet.
