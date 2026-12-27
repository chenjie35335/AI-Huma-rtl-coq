From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineDualWitness
 HumaDutPipelineWakeFind HumaDutPipelineRegisterReference HumaDutPipelinePulseCheck
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutWbRobNonzero
 HumaDutGprIqLayout HumaDutGprIqGrant HumaDutNpcDeepIqHistory HumaDutNpcDeepRecord
 HumaDutRobDonePhysical HumaDutAddMove HumaDutStqDataVersion HumaDutLdOwnerRead
 HumaDutPipelineStoreFault HumaDutPipelineSv32Store HumaDutPipelinePulseRetire.
From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelinePulseLoad.
From Huma Require Import HumaDutPipelineConsumer HumaDutPipelineLoadConsensus.
Module PipelineImpact.
Import PipelineConsumer PipelineLoadHazard.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Definition affected:=stale env s j \/ wrap env s j.
Lemma location:affected -> exists a q,
 (17<=S(S a) /\ S(S a)+3<=j)%nat /\ 0<=q<64 /\
 PipelineStoreResidency.pattern s q (S a) /\ PipelineEpochScan.bad s a q=true.
Proof.
 intros [(a&q&T&Q&(t&v&k&p&z&_&B&_)&V&H&D&P&_)|
         (a&q&T&Q&(t&v&k&p&z&_&B&_)&X&(_&_&P&_)&_)].
 - exists a,q. split;[lia|]. refine (conj Q (conj P _)).
   unfold PipelineEpochScan.bad;cbv zeta. rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec. auto.
 - exists a,q. split;[lia|auto].
Qed.
Lemma quiet:PipelineStoreWindow.quiet s j -> ~affected.
Proof.
 intros Y A. destruct (location A) as (a&q&T&Q&P&B).
 destruct Y as [H|H].
 - exact (PipelineStoreResidency.excludes s j (S a) q H ltac:(lia) Q P).
 - unfold PipelineEpochScan.bad in B;cbv zeta in B.
   rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in B.
   destruct B as [[V S0] D].
   refine (H (S(S a)) (Z.to_nat (LdOwnerRead.index (fst(s(S(S a)))) q)) T q Q V _ S0 D).
   rewrite Z2Nat.id;[reflexivity|unfold LdOwnerRead.index;apply Z.mod_pos_bound;lia].
Qed.
Lemma early:(j<=54)%nat -> ~stale env s j -> ~affected.
Proof.
 intros J U [B|(a&q&T&_&_&_&(_&_&_&_&R&_)&_)];[contradiction|lia].
Qed.
Lemma first:(j<20)%nat -> ~affected.
Proof. intros J X. destruct (location X) as (a&q&T&_). lia. Qed.
End Step.
End PipelineImpact.
