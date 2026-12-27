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
From Huma Require Import HumaDutTrapNextIrq HumaDutIrqSources HumaDutIrqWinner HumaDutIrqExact
 HumaDutIrqAllow HumaDutPriority HumaDutIrqVector HumaDutModeRef HumaDutIrqCoverage
 HumaDutEpcStep HumaDutSeip HumaDutVector HumaDutChecker HumaDutReadTrace.
From Huma Require Import HumaDutTrapNextAdmits.
From Huma Require Import HumaDutTrapNextVector HumaDutIrqMasks HumaDutIrqBits HumaDutIrqHold
  HumaDutModeEvent HumaDutCsrCause.
From Huma Require Import HumaDutTrapNextSeip HumaDutFtqPcRead HumaDutEpcTrace
  HumaDutIrqEpc HumaDutEpcRef HumaDutIrqTarget.
From Huma Require Import HumaDutTrapNextEpc HumaDutCauseRef HumaDutCauseStep.
Module PipelineIrqReport.
Import TrapNextAdmits TrapNextEpc.
Local Open Scope Z_scope.
Lemma encoded c : 0<=c<2^4 -> CsrCause.encode c=2147483648+c.
Proof.
 intro R. change (0<=c<16) in R.
 assert (D:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7 \/ c=8 \/ c=9 \/ c=10 \/ c=11 \/ c=12 \/ c=13 \/ c=14 \/ c=15) by lia.
 repeat destruct D as [D|D];subst c;reflexivity.
Qed.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis T:CsrIrq.taken old=true.
Let A:PhysicalGuard.active st:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let K:LdEnable.trap old=true.
Proof. unfold LdEnable.trap. rewrite T. reflexivity. Qed.
Lemma mode:passes st 27 <-> routing s j.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [u O].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush _ _ O K)) as Last.
 pose proof (CsrPrecise.exact_value d st H 27 bank27 i A ltac:(lia) pin27 Bound (R _ (proj1 pin27))) as V.
 fold st in Last. unfold sampled in V. rewrite Last in V.
 change (passes st 27 <-> word st 232789 = word st 100464) in V.
 destruct (ModeTrace.captured _ _ _ _ L) as [_ [P _]]. fold st old in P.
 assert (N:TrapAgreement.mismatch old=false) by (unfold TrapAgreement.mismatch,TrapCases.conflict;rewrite T;reflexivity).
 rewrite (ModeEvent.dispatch _ old O N) in P. unfold ModeEvent.next in P. rewrite K in P.
 pose proof (ModeRef.decode d st H A) as X. unfold ModeRef.result in X.
 assert (F:flag st 208728=true) by (rewrite (Interrupt.selected d st H A);exact (proj2 (IrqExact.accepted _ _ _ _ i L E T))). rewrite F in X.
 rewrite V,P,(IrqTarget.machine u old O T),(signal_word _ _ _ _ X),<- (route_iff _ _ _ _ i L E T).
 fold old st. destruct (flag old 56995),(ModeRef.delegate st);intuition discriminate.
Qed.
Lemma cause:routing s j -> (passes st 40 /\ passes st 45 <-> no_tie old).
Proof.
 intro D.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (route_iff _ _ _ _ i L E T) D) as R. fold old st in R.
 assert (F:flag st 208728=true) by (rewrite (Interrupt.selected d st H A);exact (proj2 (IrqExact.accepted _ _ _ _ i L E T))).
 destruct (CauseRef.reference d st H F) as [M S0].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound W].
 pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush p old P K)) as Y.
 pose proof (CsrCause.dut40 p old P st U T) as X.
 pose proof (CsrCause.dut45 p old P st U T) as Z0.
 fold st in Y. rewrite (IrqTarget.machine p old P T),R in X,Z0.
 assert (B:0<=IrqVector.code old<2^4).
 { unfold IrqVector.code. destruct (flag old 57020).
   - exact (proj1 (PhysicalPc.get _ _ P 57075 4 357 310 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ P 57096 4 356 167 ltac:(vm_compute;auto))). }
 assert (C:IrqVector.code old=CsrIrq.cause st <-> no_tie old).
 { pose proof (code_iff _ _ _ _ i L E T) as Q. fold old st in Q. tauto. }
 rewrite <-C,(CsrPrecise.exact_value d st H 40 bank40 i A ltac:(lia) pin40 Bound (W _ (proj1 pin40))),
    (CsrPrecise.exact_value d st H 45 bank45 i A ltac:(lia) pin45 Bound (W _ (proj1 pin45))).
 unfold sampled. rewrite Y. cbn [post spec bank40 bank45].
 rewrite X,Z0,(signal_word _ _ _ _ M),(signal_word _ _ _ _ S0), (encoded _ B),(encoded _ (proj1 (CsrIrq.code d st H))).
 destruct (ModeRef.delegate st);cbn [negb];lia.
Qed.
Theorem group:passes st 27 /\ passes st 40 /\ passes st 45 <-> routing s j /\ no_tie old.
Proof. rewrite mode. split;intros [R C];split;[exact R|apply (proj1 (cause R))|exact R|apply (proj2 (cause R))];assumption. Qed.
Theorem checker:TrapNextVector.configured s j ->
 (PhysicalChecker.checked st <-> routing s j /\ no_tie old /\ aligned st /\ Seip.stable (env j) old).
Proof.
 intro V.
 assert (H:routing s j -> no_tie old -> (PhysicalChecker.checked st <-> aligned st /\ Seip.stable (env j) old)).
 { intros M N. exact (all_ports_iff _ _ _ _ L A T (or_intror M) (or_intror N) V). }
 split.
 - intro C. destruct (proj1 group (conj (port st 27 ltac:(lia) C) (conj (port st 40 ltac:(lia) C) (port st 45 ltac:(lia) C)))) as [M N].
   exact (conj M (conj N (proj1 (H M N) C))).
 - intros (M&N&B). exact (proj2 (H M N) B).
Qed.
End Step.
End PipelineIrqReport.
