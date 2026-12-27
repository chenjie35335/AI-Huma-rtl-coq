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
From Huma Require Import HumaDutCheckerOnly HumaDutRefinement HumaDutPipelineIrqTarget
 HumaDutMemReadyFinal HumaDutContAdjacent HumaDutContLast HumaDutStateNextAge HumaDutMatchSource
 HumaDutTrapOrigin.
Module PipelineTrapTop.
Local Open Scope Z_scope.
(* Each disjunct is a necessary exclusion at a reporting IRQ. *)
Definition irq_gap pins old :=
 IrqSources.domain old=false \/
 Vector.tv old mod 4 >= 2 \/
 FtqPcRead.pc old mod 2 <> 0 \/
 (flag pins 6=true /\ flag pins 5<>Z.testbit (word old 235487) 9).
Lemma interrupt_admission pins old : CsrIrq.taken old=true ->
 (IrqCoverage.sufficient pins old <-> ~irq_gap pins old).
Proof.
 intro T. unfold IrqCoverage.sufficient,irq_gap,EpcStep.even,Seip.stable,Vector.direct.
 pose proof (Z.mod_pos_bound (Vector.tv old) 4 ltac:(lia)).
 split.
 - intros (_&D&V&PC&P) [X|[X|[X|[X Y]]]];[congruence|lia|congruence|exact (Y (P X))].
 - intro N. split;[exact T|]. split.
   + destruct (IrqSources.domain old);[reflexivity|exfalso;apply N;left;reflexivity].
   + assert (V:~ Vector.tv old mod 4 >=2) by (intro X;apply N;right;left;exact X).
     split;[lia|]. split.
     * destruct (Z.eq_dec (FtqPcRead.pc old mod 2) 0) as [X|X];[exact X|exfalso;apply N;right;right;left;exact X].
     * intro B. destruct (Bool.bool_dec (flag pins 5) (Z.testbit (word old 235487) 9)) as [X|X];[exact X|].
       exfalso. apply N. right;right;right. exact (conj B X).
Qed.
Definition irq_mismatch (env:nat->State) (s:nat->IFF) j :=
 Priority.event (env j) (env (S j)) (fst (s j)) (Slots.slot (env (S j))) /\
 irq_gap (env j) (fst (s j)).
Definition conflict (env:nat->State) (s:nat->IFF) j :=
 let old:=fst(s j) in
 DutTrace.signal (env j) reset_n_id 1 1 /\ CsrIrq.taken old=false /\ flag old 89879=true /\
 ((RobFlags.kind old 0=9 /\ TrapLogic.mode old=2) \/
  ((RobFlags.kind old 0=14 \/ RobFlags.kind old 0=15) /\
   (TrapCases.pf (TrapPriority.pages old)=true \/ RobFlags.on old 0 12=true))).
Definition rest (env:nat->State) (s:nat->IFF) j :=
 (MatchSource.diagnostics env s j /\
   (forall i, (i<8)%nat -> MemReadyFinal.slot s j i)) /\
 ContLast.link env s j /\
 (forall i, (i<7)%nat -> ContAdjacent.path env s j i) /\
 (DutTrace.signal (env j) reset_n_id 1 1 -> forall t, S (S (S t)) = j ->
    DutTrace.signal (env (S (S t))) reset_n_id 1 1 -> DutTrace.signal (env (S t)) reset_n_id 1 1 ->
    flag (fst (s (S t))) 89879 = false -> ~StateNextAge.collision env s (S t)).
Theorem residual start env s j : DutTrace.legal start env s j ->
 (Refinement.residual env s j <-> rest env s j /\ ~conflict env s j).
Proof.
 intro L.
 assert (Q:(DutTrace.signal (env j) reset_n_id 1 1 -> TrapNextReplay.failure s j = false) <-> ~conflict env s j).
 { rewrite <- (TrapNextReplay.diagnostic _ _ _ _ L),(TrapAgreement.on_trace _ _ _ _ L).
   unfold conflict,TrapAgreement.mismatch,TrapCases.conflict.
   split.
   - intros G [R K]. specialize (G R). apply not_true_iff_false in G. apply G.
     repeat rewrite andb_true_iff || rewrite orb_true_iff || rewrite negb_true_iff || rewrite Z.eqb_eq. tauto.
   - intros G R. apply not_true_iff_false. intro K.
     repeat rewrite andb_true_iff in K || rewrite orb_true_iff in K || rewrite negb_true_iff in K || rewrite Z.eqb_eq in K.
     apply G. tauto. }
 unfold Refinement.residual,rest. rewrite Q. tauto.
Qed.
Theorem clean start env s j : DutTrace.legal start env s j ->
 let old:=fst(s j) in
 (CsrIrq.taken old=true \/ flag old 89879=false \/
   (RobFlags.kind old 0<>9 /\ RobFlags.kind old 0<>14 /\ RobFlags.kind old 0<>15)) ->
 (Refinement.residual env s j <-> rest env s j).
Proof.
 intros L old K. rewrite (residual _ _ _ _ L). split;[apply proj1|].
 intro X. split;[exact X|]. unfold conflict. fold old. intros [_ [I [F [[A _]|[[A|A] _]]]]];intuition congruence.
Qed.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis T:CsrIrq.taken old=true.
Lemma complete:PhysicalChecker.checked st -> ~irq_mismatch env s j.
Proof.
 intros Z [E N].
 destruct (proj1 (PipelineIrqTarget.checker _ _ _ _ L E T) Z) as (R&U&V&P&G).
 pose proof (proj2 (TrapNextAdmits.code_iff _ _ _ _ i L E T) (conj R U)) as C.
 pose proof (proj1 (IrqExact.exact_domain _ _ _ _ i L E T) C) as D.
 pose proof (proj2 (TrapNextVector.available _ _ _ _ i L E) V) as X.
 assert (K:LdEnable.trap old=true) by (unfold LdEnable.trap;now rewrite T).
 pose proof (proj2 (TrapNextEpc.pc _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) K) P) as B.
 exact (proj1 (interrupt_admission (env j) old T) (conj T (conj D (conj X (conj B G)))) N).
Qed.
Lemma close: ~irq_mismatch env s j ->
 CheckerOnly.requirements env s (S j) /\ Refinement.prepared env s (S j).
Proof.
 intros G. split.
 - intros k J _ u n E _. injection J as ->. left. apply (proj2 (interrupt_admission _ _ T)).
   intro M. exact (G (conj E M)).
 - intros _ k J u n E _ _. injection J as ->. left. apply (proj2 (interrupt_admission _ _ T)).
   intro M. exact (G (conj E M)).
Qed.
Theorem requirements:
 (CheckerOnly.requirements env s (S j) <-> ~irq_mismatch env s j).
Proof.
 split;[intro C;exact (complete (CheckerOnly.check _ _ _ _ L C))|intro G;exact (proj1 (close G))].
Qed.
Theorem prepared: MatchSource.diagnostics env s j ->
 (Refinement.prepared env s (S j) <-> ~irq_mismatch env s j).
Proof.
 intro D. split;[|intro G;exact (proj2 (close G))].
 intro C. apply complete. apply (Refinement.on_trace _ _ _ _ L).
 - apply C. intros k J. injection J as ->. exact D.
 - intros k J. injection J as ->. unfold Refinement.compatible,TrapAgreement.mismatch,TrapCases.conflict.
   fold old. rewrite T. reflexivity.
Qed.
End Step.
End PipelineTrapTop.
