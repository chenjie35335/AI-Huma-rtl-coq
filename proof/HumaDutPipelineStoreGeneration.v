From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutWbRobEnqueue HumaDutLdOwnerOrigin
 HumaDutNpc HumaDutLdOwnerRead HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBalance HumaDutStqFastTypeQFree HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRInventory
 HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRAll HumaDutStqFastTypeQAck
 HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRing HumaDutSqCursor HumaDutRobDoneCapacity HumaDutRobDoneHistory
 HumaDutRobDoneEnqueue HumaDutStqFastTypeQBTrace HumaDutStqTrace.
From Huma Require Import HumaDutNpcDeepStaTlbDone HumaDutNpcDeepStaTlbRank
 HumaDutStqFastTypeQBPayloadFault HumaDutMemReadyStore.
From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutMemReadyPermit HumaDutMemReadyRing HumaDutMemReadyDone
 HumaDutMemReadyFinal HumaDutMemReady HumaDutContNextGate HumaDutContNextHistory HumaDutStqCommit
 HumaDutModeEvent HumaDutEdgeRetire HumaDutExistence HumaDutContinuation HumaDutEnvironment
 HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQWalk
 HumaDutStqFastTypeQOpClass HumaDutStqFastTypeNormal HumaDutStqFastTypeQPlain HumaDutStq
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutSharedIssue HumaDutSqNextReplay
 HumaDutSqNextControl HumaDutExLoadRetire HumaDutMatchReplay HumaDutStqDataHit HumaStore.
From Huma Require Import HumaDutPipelineExtend HumaDutStqUpdate.
From Huma Require Import HumaDutPipelineStoreResidual HumaDutPipelineStoreGenerationFf
 HumaDutPipelineStoreGenerationMux HumaDutPipelineRobGeneration HumaDutLdOwnerOrigin
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobGeneration.
Module PipelineStoreGeneration.
Import StqFastTypeQBPayload PipelineStoreResidual.
Lemma held init env s j i a b :
 DutTrace.legal init env s j -> (i<8)%nat -> span env s j i a b ->
 StqTrace.ff (fst(s j)) (StqTrace.qid (fst(s j)) i) 14 1=MemReady.rob_flag (fst(s j)) i.
Proof.
 intros L I B. pose proof (proj1 (StqFastTypeQBPayload.held _ _ _ _ _ _ _ L B)) as Q.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ L (proj1 B)) as O.
 destruct B as [_ [A [W G]]]. set (q:=StqTrace.qid (fst(s j)) i) in *.
 assert (Y:forall t,(a<t<=j)%nat -> PipelineStoreGenerationFf.stored (fst (s t)) q=snd (LdOwnerOrigin.assigned (fst(s a)) b)).
 { intro t. induction t as [|t IH];intros X;[lia|].
   rewrite (PipelineStoreGenerationFf.capture _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) Q).
   destruct (Nat.eq_dec t a) as [->|D].
   - destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a L ltac:(lia))) as [d H].
     assert (R:SqNextControl.fresh (fst (s a)) q=true).
     { apply (proj2 (StqFastTypeQExact.every _ _ H q Q)). exists b. split;[exact W|].
       intros k K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
     rewrite R. destruct (PipelineStoreGenerationMux.dispatched _ _ H q Q R) as (k&K&D0).
     rewrite (StqFastTypeQExact.unique _ _ _ _ K W) in D0. exact D0.
   - rewrite (proj2 (proj2 (G t ltac:(lia))) ltac:(lia)). apply IH;lia. }
 refine (eq_trans (Y j ltac:(lia)) _). symmetry. destruct a as [|t];[lia|].
 exact (PipelineRobGeneration.origin _ _ _ _ i t b L I O).
Qed.
Lemma at_event init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> StqTrace.ff st (SqCursor.position st i) 14 1=MemReady.rob_flag st i.
Proof.
 intros L A E st C Eq.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J A) as N.
 pose proof (FrontRetired.pending _ _ _ _ J N) as F.
 destruct (Frame.at_edge _ _ _ _ J) as [d H].
 apply andb_true_iff in C as [S0 Fl].
 assert (T:LdEnable.trap st=false).
 { destruct (LdEnable.trap st) eqn:R;[|reflexivity].
   unfold Stq.flush in Fl. rewrite (ModeEvent.flush d st H R) in Fl. discriminate. }
 destruct (allocated _ _ _ _ _ L E N F T S0) as (a&b&B).
 rewrite <-Eq. exact (held _ _ _ _ _ _ _ J (proj1 (RobPhysical.event _ _ _ _ _ L E)) B).
Qed.
Definition remaining st i :=
 let q:=SqCursor.position st i in
 StqTrace.ff st q 13 1=0 /\ StqTrace.ff st q 1 1=0 /\ StqTrace.ff st q 5 1=0.
Section Slots.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem lane i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> StqTrace.ff st (SqCursor.position st i) 14 1=MemReady.rob_flag st i.
Proof.
 intros I R C A. pose proof (proj1 (andb_prop _ _ C)) as Store.
 assert (V:EdgeRetire.rob_valid st i=1).
 { unfold StqCommit.rob_store,HumaStore.is_store in Store.
   exact (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ Store))). }
 pose proof (proj1 (proj1 A i (le_n _) Store)) as Eq.
 destruct (PipelineExtend.extend _ _ _ _ i L N I R V) as (env'&s'&K&B&E&_&H).
 pose proof (proj1 (H j (le_n _))) as X.
 pose proof (at_event _ _ _ _ _ K B E) as T. rewrite X in T. exact (T C Eq).
Qed.
Theorem reduce i:(i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> (MemReadyPermit.ready s j i <-> remaining st i).
Proof.
 intros I R C A. rewrite (PipelineStoreResidual.reduce _ _ _ _ L N i I R C A).
 unfold PipelineStoreResidual.remaining,remaining. cbv zeta. fold st. rewrite (lane i I R C A). tauto.
Qed.
Definition store i:=ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> remaining st i.
Theorem slots:
 (forall i,(i<8)%nat -> ContGate.rst st=true -> MemReadyDone.completed st i ->
 StqProtocol.committing st i=true -> MemReadyPermit.accepted s j i -> MemReadyPermit.ready s j i)
 <-> forall i,(i<8)%nat -> store i.
Proof.
 split.
 - intros B i I R C A. apply (proj1 (reduce i I R C A)).
   exact (B i I R (MemReadyDone.store _ _ _ _ _ L I R C) C A).
 - intros B i I R _ C A. exact (proj2 (reduce i I R C A) (B i I R C A)).
Qed.
End Slots.
End PipelineStoreGeneration.
