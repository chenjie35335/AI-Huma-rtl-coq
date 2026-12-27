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
From Huma Require Import HumaDutCsrPathRoute HumaDutCsrPathZicsr.
Import CsrPathRoute CsrNormalReadBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutTransactions.
Module CsrPathBank.
(* Only EPC low bits need a policy on the ten common CSR registers. *)
Definition epc old a :=
 (a=0x341 -> CsrNormalPort.result old mod 4=CsrNormalPort.read_csr old mod 4) /\
 (a=0x141 -> CsrNormalPort.result old mod 2=0) /\
 (a=0x141 -> CsrNormalBitMatch.reads (CsrNormalPort.ctrl old) 1 (CsrNormalPort.operand old)=true ->
   Z.testbit (CsrNormalPort.read_csr old) 1=false).
Definition allowed s k old st i :=
 ready s k old st i /\ (grant old i=true -> epc old (word old 235494)).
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
Hypothesis R:ready s k old st i.
Lemma core c : CsrNormalRead.shared c ->
 (enabled st (addr c)=true -> epc old (addr c)) -> CsrNormalMisaLink.agree s k old st i c.
Proof.
 intros T Y. pose proof (enables _ _ _ _ L E C M R (addr c)) as X. fold old st i in X.
 unfold CsrNormalMisaLink.agree. cbv zeta. rewrite <-X.
 destruct (enabled st (addr c)) eqn:D.
 - cbn [andb]. left. symmetry in X. apply andb_true_iff in X as [_ W].
   destruct R as [B K]. pose proof D as J. rewrite select,B in J. apply andb_true_iff in J as [J Addr].
   apply Z.eqb_eq in Addr.
   destruct (proj2 (K J) (or_intror (or_intror (ex_intro _ c (conj T Addr))))) as [Link Q].
   pose proof (CsrPathSource.correspondence _ _ _ _ L E C M _ W D Link) as G.
   split;[exact G|]. split;[intros F j V H0;exfalso;exact (Q F j V H0)|].
   destruct (CsrPathZicsr.operands _ _ _ _ L A C M G _ W D) as [P S]. fold old st in P,S.
   destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
   pose proof (CsrNormalRead.dut d old st H U c T W) as Z0.
   unfold fits,visible,observed_bit. cbv zeta.
   rewrite Z0,<-P,<-S. exact (Y eq_refl).
 - unfold CsrNormalReadLink.agree,CsrNormalMasked.agree,CsrNormalLink.agree,
    CsrNormalExecute.agree,CsrNormalAligned.agree. cbv zeta.
   rewrite <-X,D. exact I.
Qed.
Lemma direct n c : CsrNormalBank.shared n=true -> BankPins.lookup n=Some c ->
 CsrNormalMisaLink.bank s k old st i n c.
Proof.
 intros T B. unfold CsrNormalMisaLink.bank. rewrite T.
 apply (core _ (CsrNormalRead.bank _ _ T B)).
 destruct (CsrNormalBank.shape _ _ T B) as (Y&Z&_). unfold epc. tauto.
Qed.
Lemma remaining n f c : CsrNormalPins.lookup n=Some c -> LdEnable.trap old=false ->
 (grant old i=true -> epc old (word old 235494)) ->
 CsrNormalMisaLink.requirement s k (env k) old st i n f.
Proof.
 intros T B P. unfold CsrNormalMisaLink.requirement. rewrite T,B. intros _.
 apply (core _ (CsrNormalRead.normal _ _ T)). intro W.
 pose proof (enables _ _ _ _ L E C M R (addr c)) as X.
 pose proof (dut _ _ _ _ L E (addr c)) as Y. fold old st i in X,Y.
 rewrite X,Y in W. apply andb_true_iff in W as [G W]. apply Z.eqb_eq in W. rewrite <-W. exact (P G).
Qed.
Theorem masks : CsrPathPacket.aligned s k old st i.
Proof. exact (CsrPathRoute.packet _ _ _ _ L E C M R). Qed.
End Trace.
Definition previous (env:nat->State) s k old st i n f :=
 if Nat.eq_dec n 37 then CsrPathPacket.aligned s k old st i /\ CsrPathCommit.required env s k i
 else match BankPins.lookup n with
 | Some c => (Transactions.possible st i \/ Transactions.drives_csr old st i = true) ->
    CsrNormalMisaLink.bank s k old st i n c
 | None => CsrNormalMisaLink.requirement s k (env k) old st i n f
 end.
Definition requirement (env:nat->State) s k old st i n f :=
 if Nat.eq_dec n 37 then ready s k old st i /\ CsrPathCommit.required env s k i
 else match BankPins.lookup n with
 | Some c =>
   if CsrNormalBank.shared n then ready s k old st i
   else (Transactions.possible st i \/ Transactions.drives_csr old st i=true) ->
     CsrNormalMisaLink.bank s k old st i n c
 | None =>
   match CsrNormalPins.lookup n,LdEnable.trap old with
   | Some _,false => allowed s k old st i
   | _,_ => CsrNormalMisaLink.requirement s k (env k) old st i n f
   end
 end.
Theorem reduce start env s k :
 DutTrace.legal start env s (S k) ->
 let old:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 forall n f, requirement env s k old st i n f -> previous env s k old st i n f.
Proof.
 intros L old st i E C M n f. unfold requirement,previous.
 destruct (Nat.eq_dec n 37).
 - intros [A B]. exact (conj (masks _ _ _ _ L E C M A) B).
 - destruct (BankPins.lookup n) as [c|] eqn:T.
   + destruct (CsrNormalBank.shared n) eqn:S;[|auto].
     intros X _. exact (direct _ _ _ _ L E C M X n c S T).
   + destruct (CsrNormalPins.lookup n) as [c|] eqn:S;[|auto].
     destruct (LdEnable.trap old) eqn:Y;[auto|].
     intros [U V]. exact (remaining _ _ _ _ L E C M U n f c S Y V).
Qed.
End CsrPathBank.
