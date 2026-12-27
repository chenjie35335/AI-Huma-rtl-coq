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
From Huma Require Import HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutPriority HumaDutStoreRetirement HumaDutChecker.
From Huma Require Import HumaDutCsrPathReg HumaDutRead HumaDutRs1Rows
 HumaDutReadLanes HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFetchLine
 HumaDutStqDataVersion HumaDutArbReplay HumaDutCsrNormalSlotHistory HumaDutCsrNormalIssue
 HumaDutMatchRead.
Import Bus.
Local Open Scope Z_scope.
Module CsrPathRs1.
Definition version old k i x :=
 let a:=bitSlice x 15 20 in
 if a =? 0 then (k,0) else StqDataVersion.version old k i a.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Let x:=LoadFetch.raw st i.
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Theorem operand a : enabled st a=true -> (4 <=? LoadHistory.funct3 x)=false ->
 CsrNormalData.arg st=StqDataVersion.fetch s (version old k i x).
Proof.
 intros W N. unfold enabled in W. rewrite !andb_true_iff in W. destruct W as [[Acc _] R].
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (D:CsrIrq.taken old=false).
 { rewrite (proj1 C),<-(Interrupt.selected d st H A).
   apply andb_true_iff in Acc as [Y _]. now apply negb_true_iff. }
 pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F. rewrite Acc in F. fold x in F.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (CsrPathReg.selects d st H A Acc (CsrPathReg.form st R ltac:(rewrite F;exact N))) as [U X].
 rewrite F in X.
 destruct (DutRead.read_pair _ _ _ _ L) as (Addr & Addr2 & Data & Data2).
 pose proof (Capture.previous _ _ _ _ _ _ i L instruction_ff) as J.
 pose proof (eq_trans J (eq_trans (M D (or_intror Acc)) (eq_sym (FetchLine.previous _ _ _ _ _ L I)))) as J1.
 fold st i in Addr,Addr2,Data,Data2. fold st i x in J1. rewrite J1 in Addr,Addr2,Data,Data2.
 unfold CsrNormalData.arg.
 rewrite (Rs1Rows.read d st _ _ _ _ H Addr Addr2 X U Data Data2).
 - unfold version. cbv zeta. destruct (bitSlice x 15 20 =? 0) eqn:Z.
   + apply Z.eqb_eq in Z. rewrite Z. exact (ReadZero.zero_after _ _ _ _ L i I).
   + apply Z.eqb_neq in Z. apply (StqDataVersion.at_slot _ _ _ _ _ _ L (proj1 (proj2 E)) I).
     pose proof (proj1 Addr). lia.
 - intro Q. rewrite Q. exact (ReadZero.zero_after _ _ _ _ L i I).
 - intro Q. now rewrite Q.
Qed.
End Trace.
End CsrPathRs1.
