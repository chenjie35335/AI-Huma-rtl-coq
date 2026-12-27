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

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutPriority HumaDutStoreRetirement HumaDutChecker.
From Huma Require Import HumaDutCsrPathReg HumaDutRead HumaDutRs1Rows
 HumaDutReadLanes HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFetchLine
 HumaDutStqDataVersion HumaDutArbReplay HumaDutCsrNormalSlotHistory HumaDutCsrNormalIssue
 HumaDutMatchRead.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRs1 HumaDutCsrNormalSlotFields HumaDutPrfBank HumaDutPrfPort HumaDutStqDataProducer HumaDutArbResults HumaDutReadBank.
Import CsrNormalSlotFields Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrPathForward HumaDutCsrNormalSlotGate
 HumaDutCsrNormalRequest HumaDutCsrNormalSlotMux HumaDutStqDataTag HumaDutStqDataForward
 HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataWitness HumaDutStqDataMatchTag HumaDutStqDataResolve.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathProducer.
From Huma Require Import HumaDutCsrPathSource HumaDutCsrPathCommit HumaDutCsrPathTerminal
 HumaDutCsrNormalReadResult HumaDutCsrNormalMisaPolicy HumaDutRobDoneSpan HumaDutCsrNormalMisaLink.
Import CsrPathSource CsrPathCommand CsrNormalAligned CsrNormalReadResult.
From Huma Require Import HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue.
Module CsrPathPacket.
(* The checker switches to RV64 only for MXL=2. An earlier write that
   was reset or overwritten cannot influence the current CSR read. *)
Definition width s k :=
 forall j, CsrNormalMisaValue.latest s k j ->
   bitSlice (word (fst (s j)) 323818) 30 32<>2.
Lemma selected_width init env s k :
 DutTrace.legal init env s (S k) -> PhysicalGuard.active (fst(s(S k))) ->
 width s k -> rv32 (fst(s(S k))).
Proof.
 intros L A Q. unfold rv32. rewrite (CsrNormalMisa.reference _ _ _ _ L A).
 destruct (CsrNormalMisaValue.origin s k) as [R|(j & J & R)];rewrite R.
 - discriminate.
 - exact (Q j J).
Qed.
(* A CSR lane is routed by the committing request and the ROB prefix length.
   Only a read-modify-write needs the MISA width invariant. *)
Definition writes (s:nat->IFF) k i a :=
 Nat.eqb (RobSpan.count (fst (s k))) (S i) && accepts s k a.
Definition aligned (s:nat->IFF) k old st i :=
 enabled st 0x344=writes s k i 0x344 /\
 enabled st 0x144=writes s k i 0x144 /\
 (writes s k i 0x344 || writes s k i 0x144=true ->
   linked s k old i /\ (mode st<>1 -> width s k)).
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let old:=fst (s k).
Let st:=fst (s (S k)).
Let i:=Slots.slot (env (S k)).
Hypothesis L:DutTrace.legal start env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old=false -> PhysicalChecker.matching old st i.
Let A:=StoreRetirement.active _ _ _ _ L E.
Lemma route a : writes s k i a=terminal st i && CsrReadonly.write old a.
Proof.
 unfold writes. rewrite <- (address _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
  (CsrPathCommit.positive _ _ _ _ L E)).
 fold old. pose proof (CsrPathTerminal.terminal_iff _ _ _ _ L E) as X. fold st old i in X.
 destruct (terminal st i) eqn:T;[rewrite (proj1 X eq_refl),Nat.eqb_refl;reflexivity|].
 destruct (Nat.eqb_spec (RobSpan.count old) (S i));[specialize (proj2 X e);discriminate|reflexivity].
Qed.
Lemma active a : writes s k i a=true -> enabled st a=true ->
 linked s k old i -> CsrNormalOrigin.correspondence s k old st i.
Proof.
 rewrite route. intros W R Y. apply andb_true_iff in W as [_ W].
 exact (correspondence _ _ _ _ L E C M _ W R Y).
Qed.
Lemma transfer : aligned s k old st i -> CsrPathCommit.aligned s k old st i.
Proof.
 intros (P&Q&G). split;[exact (eq_trans P (route _))|].
 split;[exact (eq_trans Q (route _))|]. rewrite P,Q. intro Y.
 destruct (G Y) as [B R]. split.
 - apply orb_true_iff in Y as [Y|Y].
   + exact (active _ Y (eq_trans P Y) B).
   + exact (active _ Y (eq_trans Q Y) B).
 - intro F. exact (selected_width _ _ _ _ L A (R F)).
Qed.
Theorem masks : aligned s k old st i ->
 (PhysicalEvent.passes st 37 <-> CsrPathCommit.required env s k i) /\
 (PhysicalEvent.passes st 51 <-> CsrPathCommit.required env s k i).
Proof.
 intro B. exact (CsrPathCommit.masks _ _ _ _ L E C M (transfer B)).
Qed.
Theorem bank f : aligned s k old st i ->
 (CsrNormalMisaLink.requirement s k (env k) old st i 37 f <-> CsrPathCommit.required env s k i).
Proof.
 intro B. exact (CsrPathCommit.bank _ _ _ _ L E C M (transfer B) f).
Qed.
End Trace.
End CsrPathPacket.
