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
Module PipelineLoadNormal.
Import PipelineLoadNormalCache WbRobRetained.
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
Definition normal k q:=exists p,k=S p /\ path s p q.
Let R0:=PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K (PipelineLoadReturned.reduce _ _ _ _ L N0
 (PipelineLoadWindow.discharge _ _ _ _ L E N0 F I K Q)).
Lemma pa k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadPaStep.result (fst(s k)) q=(1,PipelineStorePhysical.compose old i va).
Proof.
 intros T q.
 destruct (PipelineLoadPaRoute.issued _ _ _ _ L N
  (PipelineLoadAgRoute.route _ _ _ _ L E N F I K Safe
    R0)) as (r&c&n&a&p&G&A&U&P&Z).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
 pose proof (prefix _ _ _ _ k L ltac:(destruct T;lia)) as R.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ R (proj1 (proj2 T)))) as B.
 exact (eq_trans (PipelineLoadPaHistory.latest _ _ _ _ _ _ _ _ R B A P)
  (f_equal (fun y=>(1,y)) Z)).
Qed.
Theorem matches k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadFormat.boundary (fst(s k)) q -> normal k q ->
 PipelineLoadPhysicalData.matches env s j k q.
Proof.
 intros T q A (p & R & P). subst k.
 pose proof (prefix _ _ _ _ (S p) L ltac:(destruct T;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N0;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as B.
 assert (W:ExLoadAgUpdate.stored (fst(s(S p))) q=LoadHistory.funct3 (LoadHistory.key x) mod 8).
 { destruct (PipelineLoadAgRoute.route _ _ _ _ L E N F I K Safe R0) as (t&c&n&a&G&AG&U&_).
   destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
   unfold q,x,i. rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M B AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
   rewrite <- U. reflexivity. }
 destruct (prior _ _ _ _ _ _ _ _ _ M B (proj1 (proj2 (proj2 (proj2 (proj2 P))))) (pa _ _ T) W K) as [Y Z].
 destruct (result _ _ _ _ _ _ _ M Np B P A K Y Z) as [D X].
 unfold PipelineLoadPhysicalData.matches,q. rewrite D. fold q. rewrite (proj1 P). exact X.
Qed.
End Report.
End PipelineLoadNormal.
