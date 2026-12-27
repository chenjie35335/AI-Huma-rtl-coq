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
Module PipelineLoadPhysicalData.
Import WbRobRetained PipelineLoadFormat.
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

Hypothesis Q:PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0.

Hypothesis Safe:PipelineLoadReport.safe env s j.

Let op:=LoadHistory.key x.

Let va:=PipelineLoadEffective.address env s j.
Definition raw st q:=let r:=PipelineLoadWordPins.row q in
 word st (ReadZero.id (if PipelineLoadWordMux.cached st q then PipelineLoadWordPins.y r
    else PipelineLoadWordPins.rest r)).
Definition matches k q:=let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then word d 268370=PipelineLoadExtract.extract op (word d 268370)
 else let result:=if NpcDeepLdKeep.state d q=?9 then NpcDeepLdIqLsuMux.result d q
   else NpcDeepLdIqLsuResult.value d q in
 result=PipelineLoadExtract.extract op (PipelineLoadExtract.lane (raw d q) va).
Lemma exact k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (bitSlice x 7 12<>0 -> boundary (fst(s k)) q) ->
 (PipelineLoadRetired.response env s j <-> (bitSlice x 7 12<>0 -> matches k q)).
Proof.
 intros T q A. unfold matches. cbv zeta.
 destruct (PipelineLoadWordMux.device (fst(s k)) q) eqn:MM.
 - exact (PipelineLoadFormat.device _ _ _ _ L E N0 F I K Q Safe k b T MM).
 - rewrite (PipelineLoadBus.response _ _ _ _ L E N0 F I K Q Safe k b T
     (fun NZ=>PipelineLoadFormat.localize _ _ _ _ L E N0 F I K Safe k b T NZ (A NZ))).
   unfold PipelineLoadBus.correct,PipelineLoadWord.decoded.
   rewrite (PipelineLoadFormat.source _ _ _ _ L k b T).
   pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (PipelineLoadWordMux.select _ _ _ H (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T))))).
   unfold selected,raw. fold q. rewrite MM. cbv zeta. destruct (PipelineLoadWordMux.cached _ _);reflexivity.
Qed.
Definition transfer:=bitSlice x 7 12<>0 -> exists k b,
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 let q:=ExLoadAgIssue.slot (fst(s k)) b in boundary (fst(s k)) q /\ matches k q.
Theorem reduce:transfer -> PipelineLoadRetired.response env s j.
Proof.
 intros D NZ. destruct (D NZ) as (k&b&T&A&R).
 exact (proj2 (exact k b T (fun _=>A)) (fun _=>R) NZ).
Qed.
Theorem device_word k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 PipelineLoadWordMux.device (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=true ->
 op=8195 -> PipelineLoadRetired.response env s j.
Proof.
 intros T D X. apply (proj2 (PipelineLoadFormat.device _ _ _ _ L E N0 F I K Q Safe k b T D)).
 intros NZ. unfold op,x,i in X. rewrite X. reflexivity.
Qed.
End Report.
End PipelineLoadPhysicalData.

