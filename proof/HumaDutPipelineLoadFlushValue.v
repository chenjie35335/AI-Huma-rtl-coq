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
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutPipelinePulseLoad HumaDutPrf HumaDutWbRobCommit HumaDutPipelineLoadHeld HumaDutStateNextProducer HumaDutNpcDeepLdIqLsuStable HumaDutArbReplay HumaDutArbResults HumaDutStqFastHistory.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineSv32Load HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadFlushReply
 HumaDutPipelineLoadFlushData HumaDutPipelineLoadFieldMapped HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadFieldOperand.
Module PipelineLoadFlushValue.
Import WbRobRetained PipelineLoadBoundary.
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
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Theorem sampled:PipelineLoadBoundary.supplied env s j ->
 ~PipelineLoadFieldOperand.changed env s j -> PipelineLoadWrite.value env s j.
Proof.
 intros Supply No.
 pose proof (PipelineLoadFieldMapped.sampled _ _ _ _ L E N0 Tr Arb K No) as Route.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
 apply (proj2 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr Arb K k b T)).
 intro NZ. set (q:=ExLoadAgIssue.slot (fst(s k)) b).
 assert (Ready:PipelineLoadFormat.boundary (fst(s k)) q ->
    PipelineLoadPhysicalData.matches env s j k q -> ExLoadReplay.read s j i=PipelineLoadWord.decoded env s j k q).
 { intros B Y. exact (eq_trans (PipelineLoadFlushReply.read _ _ _ _ L E N0 Tr K k b T NZ
     (PipelineLoadFlushReply.localize _ _ _ _ L E N0 Tr K k b T NZ B))
    (PipelineLoadFlushData.observed_word _ _ _ _ L E N0 Tr Arb K Route k b T Y)). }
 destruct Supply as [Z|[[Op M]|U]].
 - contradiction.
 - specialize (M k b T). unfold PipelineMemoryChecker.device in M. apply Ready.
   + pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [r H].
     pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
     pose proof (PipelineLoadDevicePort.active _ _ _ H B M) as St.
     unfold q. intro G. congruence.
   + unfold PipelineLoadPhysicalData.matches. cbv zeta. unfold q. rewrite M,Op. reflexivity.
 - destruct (U NZ) as (p&c&G&M).
   destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T G) as [<- <-].
   unfold sample in M;cbv zeta in M.
   destruct M as [Fresh|M].
   { destruct (PipelineLoadNormalSingle.normal _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(destruct T;lia))
       (proj1(proj2 T)) Fresh) as [B W].
     apply Ready;[exact B|exact (PipelineLoadFlushData.matches _ _ _ _ L N0 K Route k b T B W)]. }
   destruct (collision _ _) eqn:C.
   + rewrite (PipelineLoadFlushReply.merged _ _ _ _ L E N0 Tr K k b T NZ).
     pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [r H].
     pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
     unfold q,PipelineLoadWord.decoded. rewrite (PipelineLoadWordMux.select _ _ _ H B).
     destruct (PipelineLoadWordMux.device _ _) eqn:D.
     * pose proof (PipelineLoadDevicePort.active _ _ _ H B D) as St.
       unfold collision in C. rewrite andb_true_iff,Z.eqb_eq in C. lia.
     * unfold PipelineLoadPhysicalData.raw in M;cbv zeta in M.
       destruct (PipelineLoadWordMux.cached _ _);exact M.
   + apply Ready;[exact (clear _ _ C)|]. destruct M as [P|P];[|now apply format].
     exact (PipelineLoadFlushData.matches _ _ _ _ L N0 K Route k b T (clear _ _ C) P).
Qed.
Theorem value:PipelineLoadBoundary.supplied env s j ->
 ~PipelinePulseFinal.witness env s j -> PipelineLoadWrite.value env s j.
Proof.
 intros S0 No. apply (sampled S0). intro W. exact (No (PipelineLoadFieldOperand.original _ _ _ W)).
Qed.
Theorem transfer_exact:~PipelinePulseFinal.witness env s j ->
 (PipelineLoadWrite.value env s j <-> PipelineLoadBoundary.transfer env s j).
Proof.
 intro No. split;[|intro U;exact (value (or_intror (or_intror U)) No)].
 intros V NZ.
 pose proof (PipelineLoadFieldMapped.supplied _ _ _ _ L E N0 Tr Arb K No) as Route.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
 pose proof (proj1 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr Arb K k b T) V NZ) as W.
 exists k,b. split;[exact T|]. right;cbv zeta.
 destruct (collision _ _) eqn:C.
 - rewrite (PipelineLoadFlushReply.merged _ _ _ _ L E N0 Tr K k b T NZ) in W.
   pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [r H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
   unfold PipelineLoadWord.decoded in W. rewrite (PipelineLoadWordMux.select _ _ _ H B) in W.
   destruct (PipelineLoadWordMux.device _ _) eqn:D.
   + pose proof (PipelineLoadDevicePort.active _ _ _ H B D) as St.
     unfold collision in C. rewrite andb_true_iff,Z.eqb_eq in C. lia.
   + unfold PipelineLoadPhysicalData.raw;cbv zeta.
     destruct (PipelineLoadWordMux.cached _ _);exact W.
 - right. apply (proj2 (format _ _ _ _ _)).
   apply (proj2 (PipelineLoadFlushData.observed_exact _ _ _ _ L E N0 Tr Arb K Route k b T)).
   rewrite <- (PipelineLoadFlushReply.read _ _ _ _ L E N0 Tr K k b T NZ
     (PipelineLoadFlushReply.localize _ _ _ _ L E N0 Tr K k b T NZ (clear _ _ C))).
   exact W.
Qed.
End Report.
End PipelineLoadFlushValue.
