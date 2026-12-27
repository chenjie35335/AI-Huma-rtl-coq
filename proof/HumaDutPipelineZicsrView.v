From Huma Require Import HumaDutPipelineZicsrGrant.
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
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutCsrPathHeld HumaDutCsrPathTrapHeld
 HumaDutCsrPathAliasRead HumaDutCsrPathReadBanks HumaDutCsrPathMachineHeld.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutStatusShadow
 HumaDutTrapNextVector HumaDutCsrPathCommit HumaDutCsrPathSStatus.

From Huma Require Import HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrMasked HumaDutPipelineZicsrBypass
 HumaDutCsrPathReadValue HumaDutCsrPathMachineTail HumaDutIrqBits.
Module PipelineZicsrView.
Import CsrPathReadBanks CsrPathHeld CsrPathTrapHeld CsrPathMachineHeld CsrPathAliasRead CsrPathReadFamily.
Definition normal old st f:=
 match f with
 | Stable (Shared (Trap MEPC)) => word old 235484 mod 4=0
 | Stable (Shared (Trap SEPC)) => word old 235476 mod (if flag st 72518 then 4 else 2)=0
 | Stable (Machine MTVec) => Z.testbit (word old 235475) 1=false
 | Stable (Machine MISA) => Z.land (word old 235483) 0x3c000000=0
 | Stable (Machine MStatus) => StatusShadow.hidden (word old 235490)=0
 | SStatus => Z.land (word old 235490) 0x80000011=0
 | _ => True
 end.
Definition visible old st f :=
 if PipelineZicsrBypass.pending f then True else
 if bitSlice (word st 232775) 30 32=?2 then value_at old f=0 else normal old st f.
Lemma me old st : normal old st (Stable (Shared (Trap MEPC))) <->
 CsrPathReadValue.visible st 833 (word old (CsrPathHeld.physical (Trap MEPC))).
Proof.
 unfold CsrPathReadValue.visible,CsrPathReadValue.low. destruct (flag st 72518);reflexivity.
Qed.
Lemma se old st : normal old st (Stable (Shared (Trap SEPC))) <->
 CsrPathReadValue.visible st 321 (word old (CsrPathHeld.physical (Trap SEPC))).
Proof.
 unfold CsrPathReadValue.visible,CsrPathReadValue.low,normal. destruct (flag st 72518);reflexivity.
Qed.
Section Sample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Variable f:row.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis NZ:j<>O.
Lemma current : normal old st f -> compatible s j f.
Proof.
 intro P. destruct f as [c|[]| | ];try exact I.
 - apply (PipelineZicsrRegisters.current _ _ _ _ O _ (DutEdge.previous _ _ _ _ L) NZ).
   destruct c as [[| | | | | |[]]|[]];try exact I;try exact P.
   + exact (proj1 (me old st) P).
   + exact (proj1 (se old st) P).
 - exact (PipelineZicsrRegisters.current _ _ _ _ O SStatus (DutEdge.previous _ _ _ _ L) NZ P).
Qed.
Theorem rv32 : CsrNormalReadResult.rv32 st -> word st 216475=address f ->
 (bitSlice (word st 74574) 0 32=value_at old f <-> normal old st f).
Proof.
 intros Width Addr. split;[|intro V;exact (CsrPathReadFamily.sample _ _ _ _ _ L NZ Width Addr (current V))].
 intro V. destruct f as [[c|c]|c| | ];try exact I.
 - pose proof (PipelineZicsrMasked.shared _ _ _ _ L Width c Addr) as Q. fold old st in Q.
   rewrite Q in V. destruct c as [| | | | | |[]];try exact I.
   + apply (proj2 (me old st)). exact (PipelineZicsrMasked.low _ _ _ V).
   + apply (proj2 (se old st)). exact (PipelineZicsrMasked.low _ _ _ V).
 - pose proof (PipelineZicsrMasked.machine _ _ _ _ L Width c Addr) as Q. fold old st in Q.
   rewrite Q in V. destruct c;try exact I.
   + assert (R:Z.land (word old 235475) (2^1)=0) by (eapply PipelineZicsrMasked.dropped;[|exact V];reflexivity).
     rewrite IrqBits.singleton in R by lia. unfold normal. destruct (Z.testbit _ _);[discriminate|reflexivity].
   + change (Z.land (word old 235483) 0x3c000000=0). eapply PipelineZicsrMasked.dropped;[|exact V];reflexivity.
   + change (Z.land (word old 235490) 0xff81e615=0). eapply PipelineZicsrMasked.dropped;[|exact V];reflexivity.
 - pose proof (PipelineZicsrMasked.status _ _ _ _ L Width Addr) as Q. fold old st in Q. rewrite Q in V.
   change (Z.land (word old 235490) 0xde122=Z.land (word old 235490) 0x800de133) in V.
   apply (f_equal (fun q=>Z.land q 0x80000011)) in V. cbn beta in V. rewrite <- !Z.land_assoc in V.
   change (Z.land (word old 235490) 0=Z.land (word old 235490) 0x80000011) in V.
   rewrite Z.land_0_r in V. exact (eq_sym V).
Qed.
Theorem sample : word st 216475=address f ->
 (bitSlice (word st 74574) 0 32=value_at old f <-> visible old st f).
Proof.
 intro A. unfold visible. destruct (PipelineZicsrBypass.pending f) eqn:P.
 - split;[trivial|intros _;exact (PipelineZicsrBypass.bypass _ _ _ _ _ L NZ P A)].
 - destruct (Z.eqb_spec (bitSlice (word st 232775) 30 32) 2) as [W|W];[|exact (rv32 W A)].
   pose proof (PipelineZicsrBypass.mxl2 _ _ _ _ f L NZ W A) as Q. fold old st in Q. rewrite Q,P. split;apply eq_sym.
Qed.
End Sample.
End PipelineZicsrView.
