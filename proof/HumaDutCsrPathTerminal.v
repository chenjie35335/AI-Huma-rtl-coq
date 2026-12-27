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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathMachine HumaDutCsrPathSupervisor.
Import CsrPathWrite CsrNormalInject CsrNormalAligned CsrNormalBitMatch CsrNormalPort.
From Huma Require Import HumaDutCsrPathTail HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
 HumaDutCsrNormalReadResult HumaDutCsrNormalSkip HumaDutArbBus HumaDutReclaim HumaStoreChecker
 HumaDutCsrPathBits HumaDutCsrPathZicsr HumaDutCsrNormalMisaPolicy HumaDutChecker.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathView.
Import CsrPathBits CsrPathZicsr CsrNormalReadResult.

From Huma Require Import HumaDutCsrPathCommand HumaDutEdgeRetire
 HumaDutPriority HumaDutStoreRetirement HumaDutRobDoneSpan HumaDutCsrNormalMisaLink HumaDutCsrNormalFinal HumaDutTrapNextSeip.
Module CsrPathTerminal.
Import CsrRoute.
Lemma unchanged pins old : Seip.stable pins old <-> CsrNormalMasks.changed pins old=false.
Proof.
 unfold Seip.stable,CsrNormalMasks.changed.
 destruct (flag pins 6),(flag pins 5),(Z.testbit (word old 235487) 9); cbn;split;intros;try reflexivity;try discriminate;specialize (H eq_refl);discriminate.
Qed.
Definition stable (env:nat->State) (s:nat->IFF) j :=
 flag (env j) 6=true -> flag (env j) 5=CsrPathCommand.previous env s j.
Definition required env s j i := RobSpan.count (fst (s j))=S i -> stable env s j.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma terminal_iff : terminal st i=true <-> RobSpan.count old=S i.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobSpan.spec d old H) as [B V].
 pose proof (proj1 (V _) (proj2 (proj2 E))) as K.
 destruct (EdgeRetire.retired_source _ _ _ _ L) as [b [D R]].
 destruct b;[|discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) D)].
 fold old st in R. unfold terminal. rewrite R.
 destruct (Nat.ltb_spec i 7) as [A|A];[|split;[lia|reflexivity]].
 rewrite Z.eqb_eq.
 specialize (V (S i)). unfold EdgeRetire.rob_valid in V.
 rewrite Nat2Z.inj_succ in V.
 replace (Z.succ (Z.of_nat i)) with (Z.of_nat i+1) in V by lia.
 replace (Z.of_nat i+1+1) with (Z.of_nat i+2) in V by lia.
 pose proof (bitSlice_bounds (Z.of_nat i+1) (Z.of_nat i+2) (word old 58583)) as U.
 replace (Z.of_nat i+2-(Z.of_nat i+1)) with 1 in U by lia.
 change (0<=bitSlice (word old 58583) (Z.of_nat i+1) (Z.of_nat i+2)<2) in U. lia.
Qed.
Lemma previous_iff : Seip.stable (env j) old <-> stable env s j.
Proof.
 unfold Seip.stable,stable.
 destruct j as [|k].
 - pose proof (proj1 (proj2 E)) as R. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z).
 - unfold old. rewrite (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
End Trace.
End CsrPathTerminal.
