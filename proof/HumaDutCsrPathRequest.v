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
From Huma Require Import HumaDutMatchReplay HumaDutModeTrace.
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
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrPathField HumaDutCsrNormalRead
 HumaDutCsrNormalReadBits HumaDutCsrNormalReadLink HumaDutCsrNormalMasked HumaDutCsrNormalLink
 HumaDutCsrNormalExecute HumaDutCsrNormalBank HumaDutCsrNormalPins HumaDutCsrNormalFinal.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRoute HumaDutCsrPathZicsr.
Import CsrPathRoute CsrNormalReadBits.
Local Open Scope Z_scope.

From Huma Require Import HumaDutModeTrace HumaDutCsrPathPermit.
Module CsrPathRequest.
Definition candidate x:=existsb (Z.eqb (LoadHistory.key x)) [4211;8307;12403;20595;24691;28787].
Definition legal old x:=candidate x &&
 CsrPathPermit.permitted (bitSlice x 20 32) (word old 235493) (word old 235490).
Definition write x:=CsrNormalRequest.permits (LoadHistory.funct3 x) (bitSlice x 15 20).
Lemma code x : candidate x=true <-> CsrPathField.kind x.
Proof.
 unfold candidate,CsrPathField.kind. rewrite existsb_exists.
 split;[intros (y & Y & X);apply Z.eqb_eq in X;now subst|].
 intro T. exists (LoadHistory.key x). exact (conj T (Z.eqb_refl _)).
Qed.
Definition instruction s k old i := CsrNormalOrigin.allocation s k (MatchRead.robid old i).
Section Trace.
Variables start:State.
Variables env:nat -> State.
Variables s:nat -> IFF.
Variable k:nat.
Hypothesis L:DutTrace.legal start env s (S k).
Let old := fst (s k).
Let st := fst (s (S k)).
Let i := Slots.slot (env (S k)).
Hypothesis A:PhysicalGuard.active st.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:CsrIrq.taken old = false -> PhysicalChecker.matching old st i.
Lemma retired : LoadDecode.accepted st=true -> LoadFetch.raw st i=instruction s k old i.
Proof.
 intro E.

  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  assert (T:CsrIrq.taken old = false).
  { rewrite (proj1 C),<-(Interrupt.selected d st H A).
    unfold LoadDecode.accepted in E. apply andb_true_iff in E as [Y _]. now apply negb_true_iff. }
  pose proof (M T (or_intror E)) as F. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  unfold st,i,instruction. rewrite (FetchLine.previous _ _ _ _ _ L I). fold old i. rewrite <- F.
  change (CsrNormalOrigin.allocation s k (MatchRead.robid old i)) with (MatchReplay.dispatched s k i).
  destruct k as [|j].
  - pose proof (proj1 (proj2 (proj1 (EdgeRetire.active_iff _ _ _ _ L) A))) as R.
    destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & Y & _).
    pose proof (Retire.unique _ _ _ _ _ R Y). discriminate.
  - exact (MatchReplay.exact_word _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
Qed.

Theorem trace : let x:=instruction s k old i in request st=
 LoadDecode.accepted st && legal old x && write x.
Proof.
 intro x. unfold request. destruct (LoadDecode.accepted st) eqn:W;[|reflexivity].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X. rewrite W,(retired W) in X.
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
End Trace.
End CsrPathRequest.
