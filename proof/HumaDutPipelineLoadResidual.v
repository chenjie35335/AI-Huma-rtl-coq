From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutExLoadQueue.
From Huma Require Import HumaDutNpcDeepLdMask.


From Huma Require Import HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadAgIssue HumaDutExLoadResolve
 HumaDutExLoadLast HumaDutExLoadObserver HumaDutNpcDeepLdIqLsuClean HumaDutLdOwnerRead.
Import ExLoadOrigin ExLoadResolve ExLoadAgIssue.

From Huma Require Import HumaDutExLoadPackets HumaDutExLoadPaths HumaDutExLoadMux HumaDutExLoadFinal
 HumaDutExLoadResponse HumaDutExLoadArray HumaDutReadZero HumaDutBus HumaDutLoadCore
 HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqLsuFaultBit HumaDutPc
 HumaDutCsrPathIqLoadTag HumaDutStateNextProducer HumaDutExLoadReplay HumaDutGuard HumaDutStq.
Import ExLoadMux Bus LoadLogic ReadZero.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineLoadPfFinal
 HumaDutMemReadyPayload HumaDutMemReadySelector HumaDutMemReadySeen HumaDutMemReady
 HumaDutExLoadTree HumaDutExLoadRetire HumaDutExLoadPort HumaDutExLoadWidth
 HumaDutWbRobRetained HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutStqFastTypeQNoA HumaDutGprOrigin HumaDutGprOriginMatch HumaDutLoadHistory HumaDutIrqWinner.
From Huma Require Import HumaDutWbRobEdge HumaDutPipelineLoadReady HumaDutMemReadyFinal HumaDutMemReadyDone
 HumaDutMemReadyPermit HumaDutStqProtocol HumaDutLdEnable HumaDutContNextGate HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineExtend.
Module PipelineLoadResidual.
Definition ready (s:nat->IFF) j i:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 MemReadySelector.available d q=true /\ LdOwnerRead.owner_flag d q=MemReady.rob_flag (fst(s j)) i.
Definition same (s t:nat->IFF) j:=forall k,(k<=j)%nat -> t k=s k.
Lemma final s t j n k b:same s t j ->
 (ExLoadLast.final t j n k b <-> ExLoadLast.final s j n k b).
Proof.
 intro R. unfold ExLoadLast.final. split;intros [B [W U]];split;[exact B| |exact B|].
 - rewrite (R k ltac:(lia)) in W. split;[exact W|]. intros a P. rewrite <-(R a ltac:(lia)). exact (U a P).
 - rewrite (R k ltac:(lia)). split;[exact W|]. intros a P. rewrite (R a ltac:(lia)). exact (U a P).
Qed.
Lemma preserve s t j i:same s t j ->
 (MemReadyPayload.source t j i <-> MemReadyPayload.source s j i) /\ (ready t j i <-> ready s j i).
Proof.
 intro R. unfold MemReadyPayload.source,ready. cbv zeta. rewrite (R j ltac:(lia)).
 split.
 - split;intros (k&b&T&A);exists k,b.
   + split;[exact (proj1 (final _ _ _ _ _ _ R) T)|]. rewrite (R k ltac:(pose proof(proj1 T);lia)) in A. exact A.
   + split;[exact (proj2 (final _ _ _ _ _ _ R) T)|]. rewrite (R k ltac:(pose proof(proj1 T);lia)). exact A.
 - split;intros C k b T.
   + rewrite <-(R k ltac:(pose proof(proj1 T);lia)). exact (C k b (proj2 (final _ _ _ _ _ _ R) T)).
   + rewrite (R k ltac:(pose proof(proj1 T);lia)). exact (C k b (proj1 (final _ _ _ _ _ _ R) T)).
Qed.
Theorem lane init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 (MemReadyPayload.source s j i <-> ready s j i).
Proof.
 intros L N I R V. pose proof V as A. unfold LdEnable.valid in A.
 rewrite !andb_true_iff,Z.eqb_eq in A. destruct A as [[X _] _].
 destruct (PipelineExtend.extend _ _ _ _ i L N I R X) as (u&t&M&B&E&Y&Z).
 destruct (preserve s t j i (fun k H=>proj1 (Z k H))) as [P Q].
 rewrite <-P,<-Q,<-Y. rewrite <-Y in E.
 apply (PipelineLoadReady.selected _ _ _ _ M E B).
 rewrite (proj1 (Z j (le_n j))),Y. exact V.
Qed.
End PipelineLoadResidual.
