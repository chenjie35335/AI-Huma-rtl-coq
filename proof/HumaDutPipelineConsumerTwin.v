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
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineLoadTwin HumaDutStateNextLocal HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLdIqVersion HumaDutPipelineLoadAgLatch HumaDutExLoadAgIssue
 HumaDutPipelineImpact HumaDutPipelineFiltered HumaDutPipelineLoadEqual HumaDutPipelinePulseCheck.
Module PipelineConsumerTwin.
Import PipelineWakeFind PipelineConsumer.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Let NA:=StqFastTypeQNoA.plain _ _ _ _ L N.
Lemma power t v k p n z:source env s j t v k -> (S k<j /\ p<k)%nat ->
 pulse s t v p n z -> DutTrace.signal (env (S p)) reset_n_id 1 1.
Proof.
 intros R [J P] Y. destruct (lt_dec p t) as [B|B].
 { destruct Y as (_&_&_&_&_&H).
   exact (StateNextLocal.nonzero_running _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S p)) L ltac:(lia))
       (proj1 (proj1 (H (S(S p)) ltac:(lia))))). }
 destruct R as [t m k b A O V|a b k l K H V U|a b k l K H V U|r b h a m l K H V].
 - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E
    (proj1 (RobPhysical.event _ _ _ _ _ L E)) NA A (S p) ltac:(lia)).
 - exact (proj1 (proj1 (proj2 (proj1 (proj1 H))) (S p) ltac:(lia))).
 - exact (proj1 (proj1 (proj2 (proj1 (proj1 H))) (S p) ltac:(lia))).
 - destruct H as [Fin [[_ [A [Time [Acc _]]]] [_ [[d [_ [_ Run]]] _]]]].
   destruct (Nat.eq_dec (S p) (Nat.pred a)) as [Eq|Diff].
   + destruct a as [|a];[lia|]. cbn in Eq. rewrite Eq.
     pose proof (proj1 Fin) as R.
     pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L ltac:(lia)) (proj1 (proj2 Fin)))) as Q.
     exact (proj1 (PipelineLoadAgLatch.source _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S a)) L ltac:(lia))
       ltac:(intros u w T;apply NA;lia) Q Acc)).
   + exact (NpcDeepLifeWait.power _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia))
        (proj1 (Run (S p) ltac:(lia)))).
Qed.
Definition exposed:=PipelineRetirement.independent env s j=false /\
 exists a q t v k p z n,
 (17<=S(S a) /\ S(S a)+3<=j /\ S k<j /\ p<k /\ z<18 /\ stamp p z=S(S a))%nat /\
 0<=q<64 /\ source env s j t v k /\ v<>0 /\
 pulse s t v p n z /\ LdOwnerRead.index (fst(s(S(S a)))) q=Z.of_nat n /\
 PipelineLoadTwin.twin (fst(s(S(S a)))) n v /\
 (PipelineLoadHazard.incident env s a q \/
 (PipelineLoadHazard.wraps env s a q /\ PipelineEpochScan.scan s q a=true /\ PipelineEpochService.delay s a)).
Theorem necessary:PipelineFiltered.dependent env s j -> exposed.
Proof.
 intros [D Indep]. split;[exact Indep|].
 assert (W:exists a q,(S(S a)+3<=j)%nat /\ 0<=q<64 /\ linked env s j a q /\
   NpcDeepLdAg.sent (fst(s(S(S a)))) q=true /\ NpcDeepLdKeep.state (fst(s(S(S a)))) q=9 /\
   PipelineLoadEqual.different (fst(s(S(S a)))) q /\
   (PipelineLoadHazard.incident env s a q \/
    (PipelineLoadHazard.wraps env s a q /\ PipelineEpochScan.scan s q a=true /\ PipelineEpochService.delay s a))).
 { destruct D as [(a&q&J&Q&B&H)|(a&q&J&Q&B&Bad&H)];exists a,q;refine (conj J (conj Q (conj B _))).
   - refine (conj (proj1 H) (conj (proj1 (proj2 H)) (conj (proj1 (proj2 (proj2 H))) (or_introl H)))).
   - unfold PipelineEpochScan.bad in Bad. cbv zeta in Bad.
     rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in Bad.
     exact (conj (proj1 (proj1 H)) (conj (proj1 (proj2 (proj1 H))) (conj (proj2 Bad) (or_intror H)))). }
 destruct W as (a&q&J&Q&(t&v&k&p&z&R&[K [P [Z [Time Early]]]]&Y)&Sent&State&Diff&Case).
 set (n:=Z.to_nat (LdOwnerRead.index (fst(s(S(S a)))) q)) in *.
 assert (Idx:LdOwnerRead.index (fst(s(S(S a)))) q=Z.of_nat n).
 { unfold n. rewrite Z2Nat.id;[reflexivity|unfold LdOwnerRead.index;apply Z.mod_pos_bound;lia]. }
 destruct (PipelineWakeFind.selected init env s (S j) t v p n z L NA ltac:(lia) (power _ _ _ _ _ _ R (conj K P) Y) Z Y)
    as [_ [_ [y M]]]. rewrite Time in M.
 pose proof (PipelineLoadTwin.both init env s (S j) (S(S a)) n v y q L NA ltac:(lia) M Q Sent Idx State Diff) as Twin.
 assert (NZ:v<>0).
 { destruct Y as (_&_&_&_&[[B Eq] _]&_). rewrite <-Eq. exact (proj2 B). }
 exists a,q,t,v,k,p,z,n. split;[lia|].
 exact (conj Q (conj R (conj NZ (conj Y (conj Idx (conj Twin Case)))))).
Qed.
End Step.
End PipelineConsumerTwin.
