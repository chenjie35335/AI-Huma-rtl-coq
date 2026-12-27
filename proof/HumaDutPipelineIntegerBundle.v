From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineDualIssue HumaDutPipelineDualInteger
 HumaDutGprPositiveLookup HumaDutPipelineArithmetic HumaDutArithmetic
 HumaDutPipelinePageReport HumaDutPipelineIntegerReport HumaDutPipelineRetry.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineDualWitness
 HumaDutPipelineGprReverse HumaDutGprData HumaDutPipelineWalkContract
 HumaDutPipelineZicsrWalk HumaDutWalkNextMode HumaDutCsrIrq HumaDutLdEnable
 HumaDutPipelineStable HumaDutPipelineRetirement.
From Huma Require Import HumaDutGprCommit HumaDutGprPositive HumaDutGprPositiveAddress
 HumaDutStqFastTypeRetire HumaDutResultRd HumaDutUValue HumaDutExLoadReplay
 HumaDutCapture HumaDutCapture0 HumaDutPc HumaDutSlotsBank0.
Import Capture PhysicalPc.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineRegular
 HumaDutPipelineTrapEvent HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutStqFastTypeStore.
Module PipelineIntegerBundle.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis K:GprPositiveLookup.encoding x.
Hypothesis T:LdEnable.trap old=false.
Lemma quiet:word old 89879=0.
Proof.
 destruct (Z.eq_dec (word old 89879) 0) as [Z|W];[exact Z|].
 destruct (PipelineRegular.classify _ _ _ _ L E N0 T (or_introl K) W) as [_ D].
 pose proof (StqFastTypeStore.load_opcode _ D) as O. fold i x in O.
 unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in K. rewrite O in K. intuition discriminate.
Qed.
Definition conditions:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\
 PipelineIntegerWalk.result env s j.
Definition ports:=forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Lemma controls (A:CsrIrq.arbitration old st):
 forall n,(17<=n<=26 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 pose proof (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A) as [P Q].
 pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
 pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N quiet I K) P) as V.
 intros n R. destruct (Nat.eq_dec n 25) as [->|X];[exact P|].
 destruct (Nat.eq_dec n 26) as [->|Y];[exact Q|].
 exact (PipelineIntegerReport.controls _ _ _ _ L N E
   (PipelineFetchReport.integer_clear _ _ _ _ L E N quiet I K V) K n ltac:(lia)).
Qed.
Theorem exact:ports <-> conditions.
Proof.
 split.
 - intro P. pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E)
     (proj1 (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
       (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia)))))) as I.
   pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N quiet I K) (P 25%nat ltac:(lia))) as A.
   refine (conj (proj1 (PipelineIrqAdmits.exact _) I) (conj A _)).
   intros _ _. exact (proj1 (PipelineIntegerWalk.data _ _ _ _ L E N0 K quiet I A)
      (PipelineGprReverse.needs _ _ _ _ L E (P 69%nat ltac:(lia)))).
 - intros (M&A&G) n R. pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
   destruct (Nat.eq_dec n 25) as [->|X];[exact (proj2 (PipelineFetchReport.integer25 _ _ _ _ L E N quiet I K) A)|].
   destruct (Nat.eq_dec n 26) as [->|Y].
   { exact (proj2 (proj2 (PipelineTrapEvent.pair _ _ _ _ L E))
       (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)). }
   assert (B:(17<=n<=24 \/ 62<=n<=70)%nat) by lia.
   destruct (PipelineRetirement.independent env s j) eqn:Free.
   + exact (PipelineDualChecker.priority _ _ _ _ L E N0 K quiet I A
       (PipelineRetirement.arithmetic_source _ _ _ (or_intror Free)) n B).
   + destruct (PipelineDualWitness.decide s j i) as [D|D].
     * destruct (le_dec 69 n).
       -- exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>
          proj2 (PipelineIntegerWalk.data _ _ _ _ L E N0 K quiet I A) (G D Free))).
       -- exact (PipelineIntegerReport.controls _ _ _ _ L N E
           (PipelineFetchReport.integer_clear _ _ _ _ L E N quiet I K A) K n ltac:(lia)).
     * exact (PipelineDualChecker.priority _ _ _ _ L E N0 K quiet I A
          (or_introl (or_intror (proj2 (PipelineDualWitness.exact_test _ _ _) D))) n B).
Qed.
Lemma value (A:CsrIrq.arbitration old st):
 PhysicalEvent.passes st 69 <-> PipelineIntegerWalk.writeback env s j.
Proof.
 pose proof (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)) as P.
 pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
 pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N quiet I K) P) as V.
 exact (iff_trans (PipelineGprReverse.iff69 _ _ _ _ L E)
    (PipelineIntegerWalk.data _ _ _ _ L E N0 K quiet I V)).
Qed.
Theorem writeback (A:CsrIrq.arbitration old st):
 (PipelineDualWitness.collision s j i -> PipelineRetirement.independent env s j=true) ->
 PipelineIntegerWalk.writeback env s j.
Proof.
 intro Free. apply (proj1 (value A)).
 pose proof (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)) as P.
 pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
 pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N quiet I K) P) as V.
 refine (proj2 exact _ 69%nat ltac:(lia)).
 refine (conj (proj1 (PipelineIrqAdmits.exact _) I) (conj V _)).
 intros C D. rewrite (Free C) in D. discriminate D.
Qed.
End Report.
End PipelineIntegerBundle.
