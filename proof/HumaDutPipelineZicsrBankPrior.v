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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineZicsrValue
 HumaDutBankPins HumaDutBankDut HumaDutCsrPrecise HumaDutCsrWrite HumaDutCsrExact.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutPipelineZicsrBankRead.
Module PipelineZicsrBankPrior.
Import CsrRoute BankPins.
Definition prior n :=
 match n with
 | 34%nat => 235489
 | 35%nat => 235475
 | 42%nat => 235492
 | 43%nat => 235491
 | 46%nat => 235477
 | 52%nat => 235479
 | 53%nat => 235481
 | _ => 0 end.
Definition retained old :=
 CsrWrite.hold old /\
 forall n c, BankRead.checked n -> BankPins.lookup n=Some c ->
 PhysicalCsr.registered n=Some (BankPins.cs c) ->
 CsrReadonly.write old (BankPins.addr c)=true ->
 BankPins.dut_value old c=word old (prior n).
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Hypothesis L:DutTrace.legal start env s (S j).
Lemma capture n c: BankPins.lookup n=Some c ->
 word st (pre (BankPins.cs c))=word old (prior n).
Proof.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 repeat first [discriminate|destruct n].
 all: intro E;inversion E;subst c;cbn [cs pre csr34 csr35 csr42 csr43 csr46 csr52 csr53 bank34 bank35 bank42 bank43 bank46 bank52 bank53];unfold word.
 - rewrite (EdgeRetire.capture d old st 232777 32 235489 846 811 848 848 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232780 32 235475 846 814 848 834 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232769 32 235492 846 803 848 851 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232772 32 235491 846 806 848 850 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232805 32 235477 846 839 848 836 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232803 32 235479 846 837 848 838 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
 - rewrite (EdgeRetire.capture d old st 232800 32 235481 846 834 848 840 H U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia));reflexivity.
Qed.
Theorem exact:PipelineZicsrBankRead.unchanged old st <-> retained old.
Proof.
 split;intros [A B];split;[exact A| |exact A|];intros n c C F R W.
 - rewrite <-(capture _ _ F). exact (B n c C F R W).
 - rewrite (capture _ _ F). exact (B n c C F R W).
Qed.
End Trace.
End PipelineZicsrBankPrior.
