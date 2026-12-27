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
Module NpcDeepStaTlbOpen.
Import StqFastTypeQBTrace StqFastTypeQBPayloadAge StqFastTypeQBPayloadFault.
Lemma opened init env s t q:
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 (0<t)%nat -> DutTrace.signal (env t) reset_n_id 1 1 -> 0<=q<64 ->
 MemReadyStore.live (fst(s t)) q=true -> fault (fst(s t)) q=false -> physical (fst(s t)) q=false ->
 StqFastTypeQAck.open_entry (fst(s t)) q.
Proof.
 intros L N T R Q Live F P. split;[exact Live|].
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as (D&C0&_).
 destruct (StqFastTypeQRProof.maintained _ _ _ _ L D N C0) as [G Windows].
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ L D N G) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ L D N Ready) as Paid.
 assert (U:trace env s t) by exact (conj (proj1 Ready) (conj Paid (conj D N))).
 destruct (StqFastTypeQBTrace.history _ _ _ _ _ 0 L U T R Q Live ltac:(lia)) as (a&b&B&_).
 exact (NpcDeepStaTlbDone.required _ _ _ _ _ _ _ L N Q B F P).
Qed.
End NpcDeepStaTlbOpen.
