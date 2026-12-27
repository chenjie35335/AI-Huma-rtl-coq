From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadFallback HumaDutPipelineLoadTake
 HumaDutPipelineLoadErase HumaDutPipelineLoadSelect HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordBank
 HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect HumaDutPipelineStorePhysical
 HumaDutPipelineLoadDirect HumaDutPipelineLoadSlice HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker
 HumaDutPipelineWriteIndex HumaDutPipelineWriteRsMux HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect
 HumaDutExLoadQueue HumaDutLoadCore HumaDutLoadAddress HumaDutExLoadAgHistory HumaDutPipelineLoadPfFinal
 HumaDutStqDataReg HumaDutPipelineWriteDc HumaDutPtwNextRefFault HumaDutWalkNext.
From Huma Require Import HumaDutPipelineLoadNormalCache.
From Huma Require Import HumaDutPipelineLoadNormal HumaDutPipelineLoadChannel
 HumaDutPipelineWriteLaunch HumaDutPipelineWriteDcl HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteFault HumaDutPipelineWriteRows HumaDutPipelineEpochWinner
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuHasData
 HumaDutPipelineWriteMixed HumaDutPipelineWriteParkData HumaDutPipelineWriteParkState
 HumaDutPipelineWriteParkHit HumaDutNpcDeepLdWires HumaDutNpcDeepLdState
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush HumaDutStq.
From Huma Require Import HumaDutPipelineLoadNormalPort.
From Huma Require Import HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache
 HumaDutPipelineLoadNormalSingle HumaDutPipelineLoadBoundary.
From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeStore.
Module PipelineLoadNoTakeDelivery.
Definition controls (s:nat->IFF) k q:=
 let d:=fst(s(Nat.pred k)) in
 NpcDeepLdKeep.state (fst(s k)) q=9 /\ PipelineLoadPaSelect.hit d q=false /\
 PipelineLoadNormalPort.isolated d q.
Lemma fresh init env s k n b:DutTrace.legal init env s k -> ExLoadLast.issued (fst(s k)) n b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in controls s k q -> PipelineLoadNormalSingle.fresh s k q.
Proof.
 intros L T q [V [A B]]. destruct k as [|p].
 - destruct T as [X _]. rewrite (ExLoadLast.reset_zero _ _ _ L) in X. discriminate.
 - apply (PipelineLoadNoTake.fresh _ _ _ _ _ _ L T V);[|exact A|exact B].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ L T)) as Q.
   pose proof (proj1 (PipelineLoadNormalPort.route _ _ _ _ _ _ L T V B)) as C.
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as S0.
   destruct (PipelineLoadWordMux.device _ _) eqn:M;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q M). lia.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Hypothesis L:DutTrace.legal init env s (S j).
Theorem sample k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in controls s k q -> PipelineLoadBoundary.sample env s j k q.
Proof.
 intros [R [T _]] q C. left. exact (fresh _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) T C).
Qed.
Definition direct:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 controls s k (ExLoadAgIssue.slot (fst(s k)) b).
Theorem supplied:Priority.event (env j) (env (S j)) old i -> StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap old=false -> LoadHistory.loads (LoadHistory.key x)=true ->
 direct -> PipelineLoadBoundary.supplied env s j.
Proof.
 intros E N T K D. right;right. intro NZ.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N T (StqFastTypeStore.load_opcode _ K)) as (k&b&F).
 exists k,b. exact (conj F (sample _ _ F (D NZ k b F))).
Qed.
End Run.
End PipelineLoadNoTakeDelivery.
