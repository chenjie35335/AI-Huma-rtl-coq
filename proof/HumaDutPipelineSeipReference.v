From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

From Huma Require Import HumaDutPipelineSeipPassive HumaDutPipelineSeipContinuous
 HumaDutPipelineSeipFailure HumaDutCsrPathRequest HumaDutCsrPathRoute HumaDutCsrPathHead
 HumaDutCsrPathClassHistory HumaDutCsrPathField HumaDutStqFastTypeQNoA HumaDutFrontRetired
 HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineSeipRoute HumaDutCsrPathProgress
 HumaDutCsrPathAllocation HumaDutCsrPathSerialLive HumaDutCsrPathLink HumaDutCsrPathWindow 
 HumaDutCsrNormalImmediate HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutPipelineSeipPacket HumaDutPipelineSeipOff HumaDutPipelineSeipAddress
 HumaDutMatchDecodeBus HumaDutRobDoneCapacity HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutNpcRob
 HumaDutGprIqDispatch HumaDutCsrPathRowIssue HumaDutCsrPathField HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathWrite HumaDutCsrPathBits HumaDutCsrPathReads HumaDutCsrNormalPort HumaDutCsrNormalReadDut HumaDutStatusBits HumaDutCsrPathZicsr HumaDutCsrNormalImmediate HumaDutCsrNormalAlias.
From Huma Require Import HumaDutPipelineSeipReplay HumaDutPipelineSeipMasked HumaDutPipelineSeipPrior.
From Huma Require Import HumaDutCsrNormalBitMatch HumaDutCsrNormalAligned HumaDutCsrNormalData
 HumaDutCsrPathMachine HumaDutCsrPathSupervisor HumaDutCsrPathPermit HumaDutModeTrace.

Module PipelineSeipReference.
Import Sequential CsrPathRequest.
Definition on_address old st x a :=
 LoadDecode.accepted st && legal old x && write x && (bitSlice x 20 32=?a).
Definition execute st x :=
 CsrNormalBitMatch.drive (CsrNormalImmediate.command x) (CsrNormalImmediate.source x st)
   (CsrNormalData.prior st).
Definition update old st x n :=
 let b:=Z.testbit (word old 235487) n in
 if on_address old st x 0x144 then
   if (n=?1) && Z.testbit (word old 235491) 1 then Z.testbit (execute st x) n else b
 else if on_address old st x 0x344 then Z.testbit (execute st x) n else b.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=fetch env s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Let A:=StoreRetirement.active _ _ _ _ L E.
Lemma raw : LoadFetch.raw st i=x.
Proof.
 unfold st,i. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))). reflexivity.
Qed.
Lemma request : CsrPathRoute.request st=LoadDecode.accepted st && legal old x && write x.
Proof.
 unfold CsrPathRoute.request. destruct (LoadDecode.accepted st) eqn:W;[|reflexivity].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X. rewrite W,raw in X.
 change (word st 209152=x) in X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 fold st in H. destruct (ModeTrace.captured _ _ _ _ L) as (Q&_&R). fold st old in Q,R.
 unfold legal. destruct (candidate x) eqn:K.
 - apply code in K. rewrite <-X in K.
   rewrite (CsrPathPermit.asserted _ _ H A W K),(CsrPathField.address _ _ H K A W),X,Q,R.
   reflexivity.
 - destruct (BankRef.asserted st) eqn:Y;[|reflexivity].
   pose proof (CsrNormalImmediate.writes _ Y) as B.
   rewrite LoadHistory.canonical,X in B. rewrite (proj2 (code x) B) in K. discriminate.
Qed.
Lemma enabled a : BankRef.enabled st a=on_address old st x a.
Proof.
 rewrite CsrPathRoute.select. unfold on_address. rewrite <-request.
 destruct (CsrPathRoute.request st) eqn:R;[|reflexivity].
 apply andb_true_iff in R as [W Y].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X. rewrite W,raw in X.
 pose proof (CsrNormalImmediate.writes _ Y) as B. rewrite LoadHistory.canonical in B.
 rewrite (CsrPathField.address d st H B A W),X. reflexivity.
Qed.
Lemma result a : on_address old st x a=true -> CsrNormalData.modify st=execute st x.
Proof.
 rewrite <-enabled. intro G.
 destruct (CsrNormalImmediate.trace _ _ _ _ a L A G) as [P Q].
 fold st i in P,Q. rewrite raw in P,Q. rewrite CsrNormalBitMatch.computed,P,Q. reflexivity.
Qed.
Theorem assembled : CsrNormalAlias.value37 st=
 CsrPathBits.triple (update old st x 1) (update old st x 5) (update old st x 9).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (IrqSample.captured _ _ _ _ L) as (X&_&_&D). fold st old in X,D.
 unfold CsrNormalAlias.value37,update. rewrite !enabled.
 destruct (on_address old st x 0x144) eqn:U.
 - rewrite (CsrPathSupervisor.value d st H),X. unfold CsrPathSupervisor.mask.
   rewrite D,(result _ U),CsrPathBits.alias. reflexivity.
 - destruct (on_address old st x 0x344) eqn:M.
   + rewrite (CsrPathMachine.value d st H _ X),(result _ M),CsrPathBits.soft. reflexivity.
   + rewrite X. apply CsrPathBits.soft.
Qed.
End Trace.
End PipelineSeipReference.
