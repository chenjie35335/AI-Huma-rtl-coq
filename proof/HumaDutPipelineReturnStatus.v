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
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelinePassiveBank
 HumaDutFenceNextFetch HumaDutCsrPathDenied.
From Huma Require Import HumaDutPipelineReturnHead HumaDutModeNextLegal HumaDutLdStep
 HumaDutCsrPrecise HumaDutCsrNormalStatus HumaDutCsrNormalDut HumaDutCsrNormalStep
 HumaDutStatusBits HumaDutStatusRef HumaDutTrapNextReplay HumaDutTrapLogic HumaDutModeDut.
Import StatusBits PhysicalEvent CsrRoute.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineReturnBits HumaDutPipelineReturnRef
 HumaDutCsrCommands HumaDutCsrWrite HumaDutTrapCases.
Module PipelineReturnStatus.
Import PipelineReturnBits.
Lemma clear d old:observed d old -> LdEnable.trap old=false -> TrapAgreement.mismatch old=false.
Proof.
 intros H T. unfold TrapAgreement.mismatch. apply CsrNormalDut.fault_only.
 rewrite <- (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d old H)).
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))). exact T.
Qed.
Lemma update d old (m:bool):observed d old -> LdEnable.trap old=false ->
 flag old 89879=true -> RobFlags.kind old O=(if m then 14 else 15) ->
 CsrNormalFinal.update old=hardware m (word old 235490).
Proof.
 intros H T F K.
 assert (W:flag old 57254=false).
 { apply (Grant.disabled _ _ H). unfold Grant.access. rewrite K. destruct m;reflexivity. }
 destruct (CsrNormalDut.controls d old H T) as [M S0].
 pose proof (ReadRoute.bit_value _ _ _ _ M) as A.
 pose proof (ReadRoute.bit_value _ _ _ _ S0) as B.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (ModeDut.controls d old H))),A,andb_true_r in B.
 destruct (ModeEvent.normal d old H T) as [P R].
 pose proof (proj2 (TrapNextReplay.trap_value d old H)) as Q.
 unfold TrapNextReplay.falls,TrapNextReplay.trap_word,TrapNextReplay.ret_m,TrapNextReplay.ret_s,
   TrapNextReplay.save_m,TrapNextReplay.save_s in Q.
 rewrite A,B,P,R in Q.
 unfold CsrNormalFinal.update,CsrNormalFinal.hit,CsrNormalInject.writes,CsrReadonly.write.
 rewrite W. unfold CsrNormalFinal.ret,ModeEvent.mret,ModeEvent.sret in *.
 rewrite F,K in Q |- *. destruct m;exact (PipelineReturnRef.as_word _ _ _ _ Q).
Qed.
Lemma result d st (m:bool):observed d st -> PhysicalGuard.active st ->
 flag st 208728=false -> flag st 99521=false -> LoadDecode.accepted st=true ->
 word st 209152=ModeNextLegal.encoding m ->
 word st 100484=reference m (word st 232778).
Proof.
 intros H A I T F X.
 destruct (CsrNormalStatus.reference d st H A I T) as [_ Y].
 assert (U:word st 100484=CsrNormalStatus.result st) by (unfold word at 1;rewrite Y;reflexivity).
 assert (Q:CsrCommands.quiet st).
 { apply CsrCommands.other. rewrite LoadHistory.canonical,X. destruct m;vm_compute;intuition discriminate. }
 destruct Q as (J&G&D&P&V&L).
 rewrite U. unfold CsrNormalStatus.result,CsrNormalStatus.candidate,CsrNormalStatus.restore.
 rewrite (proj2 (andb_prop _ _ F)),J,G,D,P,V,L,X.
 pose proof (ModeNextLegal.legal d st H m A
   (LdStep.zero _ _ H 208728 160 14 ltac:(vm_compute;auto) I)
   (LdStep.zero _ _ H 99521 831 429 ltac:(vm_compute;auto) T) X) as N.
 destruct m;exact (PipelineReturnRef.restore _ _ H _ N).
Qed.
End PipelineReturnStatus.
