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
From Huma Require Import HumaDutPipelineSeipReference.
From Huma Require Import HumaDutPipelineSeipFull HumaDutCsrPathPacket HumaDutCsrPathView HumaDutCsrNormalReadResult HumaCsrChecker.
From Huma Require Import HumaDutPipelineSeipRv32 HumaDutPipelineSeipInterrupted HumaDutPipelineSeipReason.
From Huma Require Import HumaDutPipelineSeipGrant HumaDutPipelineSeipZicsr HumaDutCsrPathBundle.

From Huma Require Import HumaDutPipelineSeipIssued.
From Huma Require Import HumaDutPipelineSeipProgress HumaDutPipelineSeipImmediate HumaDutPipelineSeipOwner.
From Huma Require Import HumaDutPipelineSeipActive HumaDutPipelineSeipDecode HumaDutPipelineSeipKnownBus
 HumaDutStqFastTypeLink HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutGprOrigin HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrNormalRequest HumaDutPipelineSeipRegister HumaDutTrapPriority.
From Huma Require Import HumaDutPipelineSeipSurvivor HumaDutPipelineSeipLeak HumaDutPipelineSeipHandshake
 HumaDutReadZero.
From Huma Require Import HumaDutPipelineSeipCapture.
From Huma Require Import HumaDutPipelineSeipResidual.
From Huma Require Import HumaDutPipelineSeipTrigger HumaDutPipelineSeipFront HumaDutCsrPathMachineHeld
 HumaDutCsrPathAliasWindow HumaDutIrqDeleg HumaDutIrqSources HumaDutIrqWinner HumaDutIrqAllow
 HumaDutIrqEnabled HumaCsr.
From Huma Require Import HumaDutPipelineSeipMeip HumaDutCsrPathStep HumaDutCsrPathInject
 HumaDutCsrPathAliasPending HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineSeipSignal HumaDutPipelineSeipBranch.
From Huma Require Import HumaDutPipelineSeipStaged HumaDutBankStep HumaDutBankPins HumaDutBankDut
 HumaDutCsrNormalBank HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPipelineSeipStatic.
From Huma Require Import HumaDutCsrPathSerialLive HumaDutCsrPathGroupDone.
Module PipelineSeipBundle.
Local Open Scope Z_scope.
Import CsrPathRequest CsrPathBundle.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=Sequential.fetch env s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Lemma source:instruction s j old i=x.
Proof. exact (PipelineSeipProgress.source _ _ _ _ L E N). Qed.
Lemma granted:CsrPathRoute.grant old i=true <-> RobFlags.kind old i=7 /\ CsrNormalBuffer.valid old=true.
Proof.
 pose proof (CsrPathHead.grant _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as G.
 fold old in G. rewrite G,T,andb_true_r,andb_true_iff,Z.eqb_eq. reflexivity.
Qed.
Theorem handshake:progress env s j old i x <-> CsrPathRoute.grant old i=candidate x && write x.
Proof.
 unfold progress. destruct (candidate x && write x) eqn:Q.
 - apply andb_true_iff in Q as [K W]. split.
   + intros P.
     assert (F:CsrPathProgress.fired env s j).
     { destruct P as [C|F]; [|exact F].
       exact (CsrPathGroupDone.fires _ _ _ _ _ L E T (eq_trans (f_equal candidate source) K) C). }
     destruct (CsrPathProgress.witnessed _ _ _ _ (DutEdge.previous _ _ _ _ L) F) as (h&V&U).
     pose proof (proj1 (CsrPathSerialLive.trace _ _ _ _ _ _ L E V U)) as Ty.
     exact (proj1 (PipelineSeipProgress.fresh _ _ _ _ L E N Ty T W)).
   + intro G. left. exact (PipelineSeipOwner.contract _ _ _ _ _ L E N (proj1 (proj1 granted G))).
 - split.
   + intro H. destruct (CsrPathRoute.grant old i) eqn:G;[|reflexivity].
     destruct (proj1 granted G) as [Ty V].
     pose proof (PipelineSeipProgress.candidate _ _ _ _ L E N Ty) as B. fold i in B. fold x in B. rewrite B in Q.
     assert (W:write (instruction s j old i)=false) by (rewrite source;exact Q).
     destruct (CsrPathProgress.stale _ _ _ _ L E T Ty W V) as (q&J&_&I).
     exfalso. exact (H Ty V q J I).
   + intros G Ty V. pose proof (proj2 granted (conj Ty V)). congruence.
Qed.
Theorem exact_at:consistent env s j old st i <->
 CsrPathRoute.grant old i=candidate x && write x /\ operands env s j old x.
Proof. unfold consistent. rewrite source,T,handshake. reflexivity. Qed.
Hypothesis K:candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Theorem known:consistent env s j old st i <->
 if write x then operands env s j old x else ~PipelineSeipSurvivor.outstanding s j.
Proof.
 rewrite exact_at,K,andb_true_l. destruct (write x) eqn:W.
 - pose proof (proj1 (PipelineSeipRegister.fresh _ _ _ _ L E N T K A W)) as G. fold old i in G. rewrite G. tauto.
 - pose proof (PipelineSeipSurvivor.grant _ _ _ _ L E N T K A) as U. fold old i in U. rewrite <- U.
   split;[intros [G _];congruence|]. intro H. split.
   + destruct (CsrPathRoute.grant old i);congruence.
   + intros D. congruence.
Qed.
End Trace.
End PipelineSeipBundle.
