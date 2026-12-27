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
From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadEnSent.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelinePulseFinal HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadPfFinal HumaDutLdEnable HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadField
 HumaDutCsrIrq HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode HumaDutNpcNextIndirect.

From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutPipelineMemoryRisk HumaDutPipelineConsumerTwin HumaDutPipelineWakeEarly
 HumaDutStqFastTypeQBPaidResident HumaDutPipelineIntegerReplay HumaDutPipelineIntegerWbCross
 HumaDutStqFastHistory HumaDutWbRobCommit HumaDutArbResults HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFree HumaDutNpcDeepLdIqLsuSticky HumaDutNpcDeepLdIqLsuSpan HumaDutWbRobRetained
 HumaDutWbRobEdge HumaDutStqDataVersion HumaDutCsrPathIqOperandMap HumaDutNpcDeepLdIqVersion.
From Huma Require Import HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutArbReplay.
Module PipelineRecentPair.
Import PipelineMemoryRisk PipelineRegisterReference PipelineWakeFind WbRobRetained.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Let ver b:=version old j i x b.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Let P:=DutEdge.previous _ _ _ _ L.
Let NA:=StqFastTypeQNoA.plain _ _ _ _ L N.
Lemma consumer t v q:PipelineConsumer.source env s j t v q ->
 exists m,WbRobNonzero.allocated_lane s j n t m.
Proof.
 intro R. destruct R as [t m k b A O V|a b k l K H V U|a b k l K H V U|k b h a m l K H V].
 - now exists m.
 - pose proof (proj1 (proj2 H)) as Age. destruct a as [|t];[lia|].
   pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ P (proj1 H)) as R0.
   exists b. exact (conj (conj (proj1 (proj1 R0)) (conj (proj1 (proj2 (proj1 H))) (proj2 (proj2 (proj1 R0))))) (proj2 R0)).
 - pose proof (proj1 (proj2 H)) as Age. destruct a as [|t];[lia|].
   pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ P (proj1 H)) as R0.
   exists b. exact (conj (conj (proj1 (proj1 R0)) (conj (proj1 (proj2 (proj1 H))) (proj2 (proj2 (proj1 R0))))) (proj2 R0)).
 - exists m. destruct H as [Fin [Pa [Alloc D]]].
   destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V0 & _).
   pose proof (proj1 (RobPort.coordinates _ _ V0 B)) as J. fold i old n in J.
   pose proof (StqFastTypeStore.load_opcode _ K) as O. fold i x in O.
   assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
   assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
   { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
       (GprOriginLink.retained _ _ _ _ n P J NZ)). }
   fold old i in Fin. rewrite Tag in Fin. destruct Fin as [T [Write Un]].
   destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (Un u ltac:(lia))).
Qed.
Lemma active t d h z k b:PipelineConsumer.source env s j t (snd (ver b)) k ->
 (S k<j /\ h<k /\ z<18)%nat ->
 pulse s t (snd (ver b)) h d z ->
 StqFastHistory.active s (stamp h z) (fst (ver b)).
Proof.
 intros R J Y.
 pose proof (PipelineConsumerTwin.power _ _ _ _ L N E t _ k h d z R ltac:(lia) Y) as Power.
 destruct (PipelineWakeFind.selected init env s (S j) t _ h d z L NA ltac:(lia) Power ltac:(lia) Y)
   as [_ [Hist _]].
 destruct (consumer _ _ _ R) as [m Alloc].
 assert (Bound:(fst (ver b)<=j)%nat).
 { unfold ver,version,AddMove.version,StqDataVersion.rs2. destruct b;
    destruct (_=?0);[apply Nat.le_refl|apply StqDataVersion.bounded|apply Nat.le_refl|apply StqDataVersion.bounded]. }
 intros r G. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ r P ltac:(lia))).
 destruct (le_dec r t).
 - exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S r) L ltac:(lia)) (proj1 (proj1 (Hist ltac:(lia) (S r) ltac:(lia))))).
 - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E (proj1 (RobPhysical.event _ _ _ _ _ L E)) NA Alloc r ltac:(lia)).
Qed.
Definition paired (s:nat->IFF) p u q d:=
 NpcDeepLdKeep.writing (fst(s p)) q &&
 NpcDeepLdFree.deferred (fst(s p)) q && negb (NpcDeepLdIqLsuSticky.second (fst(s p)) q) &&
 NpcDeepLdKeep.writing (fst(s u)) q &&
 negb (NpcDeepLdFree.deferred (fst(s u)) q) && NpcDeepLdIqLsuSticky.second (fst(s u)) q &&
 forallb (fun r=>NpcDeepLdWindow.present s q r &&
   (LdOwnerRead.index (fst(s r)) q=?Z.of_nat d) &&
   negb (ExLoadAgUpdate.accepted (fst(s r)) q)) (seq p (S u-p)) &&
 forallb (fun r=>negb (NpcDeepLdWindow.pushed s q r) &&
   negb (WbRobEdge.replaced (fst(s r)) d)) (seq p (u-p)).
Definition pair (s:nat->IFF) (v:nat*Z):=
 match latest s (snd v) (fst v) with
 | None=>false
 | Some u=>match latest s (snd v) u with
   | None=>false
   | Some p=>negb (PipelineIntegerReplay.merged s p (snd v)=?PipelineIntegerReplay.merged s u (snd v)) &&
     collision s p && existsb (fun q=>paired s p u (Z.of_nat q) (Z.to_nat (LdOwnerRead.index (fst(s p)) (Z.of_nat q)))) (seq 0 64)
   end
 end.
Theorem needed t d h z k b:PipelineConsumer.source env s j t (snd (ver b)) k ->
 (S k<j /\ h<k /\ z<18 /\ 17<=stamp h z)%nat ->
 pulse s t (snd (ver b)) h d z ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst (ver b)) d (snd (ver b)) ->
 pair s (ver b)=true.
Proof.
 intros R J Y C.
 pose proof (active t d h z k b R ltac:(lia) Y) as A.
 assert (Time:(stamp h z<k)%nat) by (unfold stamp;destruct (z<?4)%nat;lia).
 set (p:=stamp h z) in *.
 destruct C as [(u&q&U&Q&Un&Held&W&W'&D&S0&D'&S1&Mid&Rest&Read&Af&Diff) [(r&Rv&H0&_&B&G) (t0&q0&_&_&(_&_&_&tail&_&Or&_)&_&_&Ne)]].
 assert (Hit:collision s p=true).
 { apply existsb_exists. exists (Z.to_nat r). split;[apply in_seq;lia|].
   unfold PipelineEpochScan.bad;cbv zeta. replace (S(S(p-2))) with p by lia.
   rewrite Z2Nat.id by lia. rewrite !andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec. auto. }
 assert (Early:ArbResults.results (fst(s p)) (snd (ver b))<>[]).
 { intro M. assert (Zero:PipelineIntegerReplay.merged s p (snd (ver b))=0) by (unfold PipelineIntegerReplay.merged;now rewrite M).
   rewrite Zero in Or,Ne. symmetry in Or. apply Z.lor_eq_0_iff in Or. exact (Ne (eq_sym (proj1 Or))). }
 assert (Late:ArbResults.results (fst(s u)) (snd (ver b))<>[]).
 { intro M. apply Diff. rewrite <-Af. symmetry.
   destruct (ArbResults.results (fst(s p)) (snd (ver b))) as [|y ys] eqn:E0;[contradiction|].
   apply (PipelineIntegerReplay.first s p (fst (ver b)) (snd (ver b)) y ltac:(lia) A).
   - rewrite E0;now left.
   - intros t1 T1. destruct (Nat.lt_trichotomy t1 u) as [Z0|[->|Z0]];[apply Mid;lia|exact M|apply Rest;lia]. }
 unfold pair. rewrite (PipelineMemoryRisk.last s _ _ u (proj2 U) Late Rest),
   (PipelineMemoryRisk.last s _ u p ltac:(lia) Early Mid),(proj2 (Z.eqb_neq _ _) Diff),Hit.
 rewrite !andb_true_iff. split;[auto|].
 apply existsb_exists. exists (Z.to_nat q). split;[apply in_seq;lia|].
 rewrite Z2Nat.id by lia. rewrite (proj1 (proj2 (proj1 Held p ltac:(lia)))),Nat2Z.id. unfold paired. rewrite W,D,S0,W',D',S1. cbn [negb andb].
 rewrite andb_true_iff. split;apply forallb_forall;intros y Z0;apply in_seq in Z0.
 - destruct (proj1 Held y ltac:(lia)) as (P0&I&M).
   rewrite P0,I,Z.eqb_refl,M. reflexivity.
 - rewrite (proj2 Held y ltac:(lia)),(Un y ltac:(lia)). reflexivity.
Qed.
Definition alarm:=existsb (fun b=>pair s (ver b)) [false;true].
Theorem detected t d h z k b:PipelineConsumer.source env s j t (snd (ver b)) k ->
 (S k<j /\ h<k /\ z<18 /\ 17<=stamp h z)%nat ->
 pulse s t (snd (ver b)) h d z ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst (ver b)) d (snd (ver b)) ->
 alarm=true.
Proof.
 intros R J Y C. apply existsb_exists. exists b. split;[destruct b;cbn;auto|].
 exact (needed _ _ _ _ _ _ R J Y C).
Qed.
End Trace.
End PipelineRecentPair.
