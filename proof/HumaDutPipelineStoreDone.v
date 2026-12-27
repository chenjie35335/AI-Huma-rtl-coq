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
From Huma Require Import HumaDutPipelineStoreResidual HumaDutPipelineStoreGeneration
 HumaDutPipelineStoreCommitWindow HumaDutSqNextWb HumaDutStqFastTypeQCredit
 HumaDutStqFastTypeQBalance HumaDutRobDoneHistory HumaDutWbRobRetained.
From Huma Require Import HumaNative HumaNativeSweep HumaDutInput HumaDutPipelineStoreCommit HumaDutPipelineStoreDoneStep 
 HumaDutPipelineStoreMmio HumaDutPipelineStoreDrain HumaDutPipelineStorePf.
Module PipelineStoreDone.
Import PipelineStoreDoneStep.
Lemma pending init env s a j q :
 DutTrace.legal init env s j -> PipelineStoreCommit.waiting s a j q -> low (fst(s j)) q.
Proof.
 intros L (Q&T&Fresh&Y). enough (forall t,(a<t<=j)%nat -> low (fst(s t)) q) by (apply H;lia).
 induction t as [|t IH];intro U;[lia|].
 pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia)) as K.
 apply (step _ _ _ _ _ K Q).
 destruct (Nat.eq_dec t a) as [->|D];[now left|right].
 destruct (Y t ltac:(lia)) as [C N].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ K)) as [d [H [A B]]].
 assert (V:Bus.routed d (fst(s t))).
 { intros f p n X. unfold Bus.input_at in X.
   destruct (row_at inputs p n) as [[k w b h e]|] eqn:E; [|contradiction].
   destruct h; [contradiction|]. change (k=f) in X. subst f.
   destruct (B _ _ _ E) as [v [_ W]]. eexists. exact (eq_trans (A _ _ _ E) W). }
 exact (quiet_step _ _ H _ Q (N ltac:(lia)) (PipelineStoreDrain.clear _ _ H V _ Q C)
     (PipelineStoreMmio.clear _ _ _ H Q C) (IH ltac:(lia))).
Qed.
Lemma at_event init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> StqTrace.ff st (SqCursor.position st i) 5 1=0.
Proof.
 intros L A E st C Eq. destruct (PipelineStoreCommit.history _ _ _ _ _ L A E C Eq) as (a&W).
 exact (proj1 (pending _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) W)).
Qed.
Section Slots.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem lane i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> StqTrace.ff st (SqCursor.position st i) 5 1=0.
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
Theorem ready i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> MemReadyPermit.ready s j i.
Proof.
 intros I R C A. apply (proj2 (PipelineStoreCommit.reduce _ _ _ _ L N i I R C A)).
 exact (lane i I R C A).
Qed.
End Slots.
End PipelineStoreDone.
