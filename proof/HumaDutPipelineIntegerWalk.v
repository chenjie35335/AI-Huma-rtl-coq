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
Module PipelineIntegerWalk.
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
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Definition writeback:=bitSlice x 7 12<>0 ->
 UValue.write st x (Capture.prior old i pc pc_in)=
 Some (ExLoadReplay.read s j i).
Lemma data:PipelineFetchReport.accepts old i=true ->
 (GprData.needs s j i <-> writeback).
Proof.
 intro A.
 pose proof (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A) as C.
 pose proof (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E
   (conj C K))) as D.
 destruct (NormalBank.details _ _ _ D) as [_ [Acc Match]].
 destruct (OrdinaryEntry.quiet _ _ _ _ L E F I) as [T X].
 assert (B:GprPositiveAddress.normal old st i).
 { split;[exact (StqFastTypeRetire.clean _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E T)|].
   split;[exact (proj1 (proj1 (orb_false_iff _ _) T))|]. split;[|exact Acc].
   unfold ResultRd.trapped,LoadLogic.flag,st. rewrite X,(proj2 (proj2 C)). reflexivity. }
 pose proof (proj1 (GprPositive.address _ _ _ _ L E Match B K)) as Addr.
 pose proof (GprCommit.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) as Y.
 pose proof (GprPositive.reduce _ _ _ _ L E Match B K) as Z.
 split.
 - intro V. refine (proj1 Z _). apply (proj2 Y).
   exact (conj (GprPositive.needs _ _ _ _ Addr) (conj (GprPositive.needs _ _ _ _ Addr) V)).
 - intro V. exact (proj2 (proj2 (proj1 Y (proj2 Z V)))).
Qed.
Definition result:=PipelineDualWitness.collision s j i ->
 PipelineRetirement.independent env s j=false -> writeback.
Definition ready:=PipelineFetchReport.accepts old i=true /\
 CsrPathExact.required env s j i /\ WalkMode.records old st i /\ result.
Theorem checker:PhysicalChecker.checked st <-> ready.
Proof.
 assert (B:PipelineFetchReport.accepts old i=true ->
   NormalBank.common old st i (Sequential.fetch env s j i)).
 { intro A. exact (Arithmetic.common _ _ _ _ L E (PipelineArithmetic.normal_clear _ _ _ _ L N E
   (conj (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A) K))). }
 split.
 - intro C. pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K)
     (PipelinePageReport.necessary env s j C)) as A.
   pose proof (B A) as D.
   refine (conj A (conj (proj1 (proj1 (CsrPathExact.masks _ _ _ _ L E D))
        (PipelineStable.checker_port _ 37%nat C ltac:(lia))) (conj _ _))).
   + destruct D as (T&_&_&_&Arb&_).
     assert (U:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
     apply (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E Arb U)).
     apply (PipelineWalkContract.reverse _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
     intros n R. exact (PipelineStable.checker_port _ n C ltac:(lia)).
   + intros _ _. refine (proj1 (data A) _). exact (PipelineGprReverse.needs _ _ _ _ L E
       (PipelineStable.checker_port _ 69%nat C ltac:(lia))).
 - intros (A&U&W&G).
   refine (proj2 (CsrPathExact.all_ports _ _ _ _ L E (B A) _ (or_introl W)) U).
   destruct (PipelineRetirement.independent env s j) eqn:Free.
   + exact (PipelineDualChecker.priority _ _ _ _ L E N0 K F I A
       (PipelineRetirement.arithmetic_source _ _ _ (or_intror Free))).
   + destruct (PipelineDualWitness.decide s j i) as [Y|Y].
     * intros n R. destruct (le_dec 69 n).
       -- exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>proj2 (data A) (G Y Free))).
       -- exact (PipelineIntegerReport.controls _ _ _ _ L N E
           (PipelineFetchReport.integer_clear _ _ _ _ L E N F I K A) K n ltac:(lia)).
     * exact (PipelineDualChecker.priority _ _ _ _ L E N0 K F I A
          (or_introl (or_intror (proj2 (PipelineDualWitness.exact_test _ _ _) Y)))).
Qed.
End Report.
End PipelineIntegerWalk.
