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
Module PipelineLoadNormalSingle.
Import WbRobRetained PipelineLoadNormalPort.
(* Only control signals from the addressed LDQ entry are required. *)
Definition path (s:nat->IFF) p q:=
 let d:=fst(s p) in let e:=fst(s(S p)) in
 NpcDeepLdKeep.state e q=9 /\ PipelineLoadSample.taking e q=false /\
 PipelineLoadWordMux.device d q=false /\ PipelineLoadPaSelect.hit d q=false /\
 isolated d q.
Definition fresh (s:nat->IFF) k q:=exists p,k=S p /\ path s p q.
Lemma normal init env s k n b: DutTrace.legal init env s k ->
 ExLoadLast.issued (fst(s k)) n b ->
 let e:=fst(s k) in let q:=ExLoadAgIssue.slot e b in
 fresh s k q -> PipelineLoadFormat.boundary e q /\ PipelineLoadNormal.normal s k q.
Proof.
 intros L T e q (p&Z&V&A&D&H&F). subst k. destruct (route _ _ _ _ _ _ L T V F) as [C Y].
 split;[exact (ready _ _ _ _ _ L F)|]. exists p.
 exact (conj eq_refl (conj V (conj A (conj D (conj C (conj H Y)))))).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis Q:PipelineLoadWindow.inputs env s j.

Hypothesis Safe:PipelineLoadReport.safe env s j.

Let op:=LoadHistory.key x.

Let va:=PipelineLoadEffective.address env s j.
Theorem single k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let e:=fst(s k) in let q:=ExLoadAgIssue.slot e b in fresh s k q ->
 PipelineLoadFormat.boundary e q /\ PipelineLoadPhysicalData.matches env s j k q.
Proof.
 intros T e q P.
 destruct (normal _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(destruct T;lia)) (proj1(proj2 T)) P) as [B W].
 exact (conj B (PipelineLoadNormal.matches _ _ _ _ L E N0 F I K Q Safe k b T B W)).
Qed.
Definition cases:=bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let e:=fst(s k) in let q:=ExLoadAgIssue.slot e b in
 fresh s k q \/ (PipelineLoadFormat.boundary e q /\
  (PipelineLoadNormal.normal s k q \/ PipelineLoadPhysicalData.matches env s j k q)).
Theorem transfer:cases -> PipelineLoadPhysicalData.transfer env s j.
Proof.
 intros H NZ. destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&T).
 exists k,b. split;[exact T|].
 destruct (H NZ _ _ T) as [P|[A [R|R]]];[exact (single _ _ T P)| |exact (conj A R)].
 exact (conj A (PipelineLoadNormal.matches _ _ _ _ L E N0 F I K Q Safe _ _ T A R)).
Qed.
Theorem supplied:cases -> PipelineMemoryChecker.supplied env s j.
Proof. intro C. right. right. exact (transfer C). Qed.
End Report.
End PipelineLoadNormalSingle.
