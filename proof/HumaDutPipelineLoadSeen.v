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
From Huma Require Import HumaDutPipelineLoadGeneration HumaDutPipelineRobGeneration
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadTake HumaDutPipelineLoadPresent
 HumaDutPipelineLoadResidual HumaDutPipelineLoadAgReady HumaDutPipelineLoadChannel
 HumaDutNpcDeepLdKeep HumaDutPipelineLoadWordMux.
Module PipelineLoadSeen.
Definition pending (s:nat->IFF) j i:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 (NpcDeepLdKeep.state d q=6 \/ NpcDeepLdKeep.state d q=9) ->
 MemReadySelector.available d q=true.
Theorem reduce init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 (PipelineLoadResidual.ready s j i <-> pending s j i).
Proof.
 intros L N I R V. split.
 - intros A k b F d q _. exact (proj1 (A k b F)).
 - intros A k b F d q. split.
   + pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(pose proof (proj1 F);lia)) as K.
     pose proof (proj1 (proj2 F)) as O.
     pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ K O) as S.
     unfold NpcDeepLdResponse.returning in S. cbv zeta in S.
     rewrite !orb_true_iff,!Z.eqb_eq in S.
     destruct S as [[U|U]|U];[exact (A k b F (or_introl U))| |exact (A k b F (or_intror U))].
     destruct (Frame.at_edge _ _ _ _ K) as [x H].
     pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ K O)) as Q.
     destruct (PipelineLoadChannel.channel _ _ _ _ _ _ K O) as (c&e&M&W&_&E).
     pose proof (PipelineLoadDeviceSeen.source x d q c e H Q M W E U) as T.
     destruct (MemReadySelector.available d q) eqn:B;[reflexivity|].
     pose proof (proj1 (PipelineLoadTake.inactive x d q H Q (PipelineLoadPresent.taking x d q H Q B))) as D.
     congruence.
   + destruct (PipelineLoadGeneration.origin _ _ _ _ _ _ _ L N I R V F) as (t&m&O&E).
     exact (eq_trans E (eq_sym (PipelineRobGeneration.origin _ _ _ _ _ _ _ L I O))).
Qed.
End PipelineLoadSeen.
