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
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrPathField HumaDutCsrNormalRead
 HumaDutCsrNormalReadBits HumaDutCsrNormalReadLink HumaDutCsrNormalMasked HumaDutCsrNormalLink
 HumaDutCsrNormalExecute HumaDutCsrNormalBank HumaDutCsrNormalPins HumaDutCsrNormalFinal.
Import Bus.
Local Open Scope Z_scope.
Module CsrPathRoute.
(* One commit event and one instruction packet determine the complete
   CSR write-enable vector, regardless of the number of mapped registers. *)
Definition request st:=LoadDecode.accepted st && BankRef.asserted st.
Definition grant old i:=Nat.eqb (RobSpan.count old) (S i) &&
 (Grant.access old && CsrNormalBuffer.valid old).
Definition decoded s k old i:=
 CsrNormalIssue.address (CsrNormalSlotHistory.source s k)=
 bitSlice (CsrNormalOrigin.allocation s k (MatchRead.robid old i)) 20 32.
Definition covered a :=
 a=0x344 \/ a=0x144 \/ exists c, CsrNormalRead.shared c /\ a=addr c.
Definition ready s k old st i:=
 request st=grant old i /\
 (grant old i=true -> decoded s k old i /\
  (covered (word st 216475) -> CsrPathSource.linked s k old i /\
  (mode st<>1 -> CsrPathPacket.width s k))).
Lemma select st a : enabled st a=request st && (word st 216475=?a).
Proof.
 unfold request,enabled. rewrite <-!andb_assoc. now rewrite (andb_comm (word st 216475=?a)).
Qed.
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
Lemma reference : request st=true ->
 word st 216475=bitSlice (CsrNormalOrigin.allocation s k (MatchRead.robid old i)) 20 32.
Proof.
 intro R. assert (G:enabled st (word st 216475)=true) by (rewrite select,R,Z.eqb_refl;reflexivity).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply andb_true_iff in R as [Acc Code].
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X. fold st i in X. rewrite Acc in X.
 pose proof (CsrNormalImmediate.writes _ Code) as Y. rewrite LoadHistory.canonical in Y.
 rewrite (CsrPathField.address d st H Y A Acc),X.
 pose proof (CsrNormalOrigin.retired _ _ _ _ L A C M _ G) as J. fold old st i in J. now rewrite J.
Qed.
Lemma dut a : terminal st i && CsrReadonly.write old a=grant old i && (word old 235494=?a).
Proof.
 pose proof (CsrPathPacket.route _ _ _ _ L E a) as T. fold old st i in T.
 pose proof (CsrPathCommand.address _ _ _ _ a (DutEdge.previous _ _ _ _ L)
  (CsrPathCommit.positive _ _ _ _ L E)) as W.
 rewrite <-T. unfold CsrPathPacket.writes. rewrite <-W. fold old.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 unfold CsrReadonly.write,grant. rewrite (BankRead.grant_value d old H),(Grant.grant d old H),andb_assoc. reflexivity.
Qed.
Lemma issued : grant old i=true -> CsrNormalIssue.address (CsrNormalSlotHistory.source s k)=word old 235494.
Proof.
 intro G. pose proof (dut (word old 235494)) as X. rewrite G,Z.eqb_refl in X.
 apply andb_true_iff in X as [_ W].
 exact (proj1 (proj2 (proj2 (CsrNormalIssue.trace _ _ _ _ _ L A W)))).
Qed.
Hypothesis R:ready s k old st i.
Theorem enables a : enabled st a=terminal st i && CsrReadonly.write old a.
Proof.
 destruct R as [J Q]. rewrite select,dut,J.
 destruct (grant old i) eqn:G;[|reflexivity].
 destruct (Q eq_refl) as [D _]. unfold decoded in D. rewrite (issued G),<- (reference J) in D.
 now rewrite D.
Qed.
Theorem packet : CsrPathPacket.aligned s k old st i.
Proof.
 unfold CsrPathPacket.aligned.
 pose proof (CsrPathPacket.route _ _ _ _ L E 0x344) as X.
 pose proof (CsrPathPacket.route _ _ _ _ L E 0x144) as Y.
 fold old st i in X,Y. rewrite X,Y,<-!enables.
 split;[reflexivity|]. split;[reflexivity|].
 rewrite !select. intro G. destruct R as [F B]. rewrite F in G.
 assert (T:grant old i=true) by (destruct (grant old i);[reflexivity|discriminate]).
 apply (proj2 (B T)). rewrite T in G. cbn [andb] in G.
 apply orb_true_iff in G as [G|G];apply Z.eqb_eq in G;[left|right;left];exact G.
Qed.
End Trace.
End CsrPathRoute.
