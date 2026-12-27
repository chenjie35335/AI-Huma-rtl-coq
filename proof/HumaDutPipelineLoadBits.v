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
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineLoadHeld HumaDutPrf HumaDutPipelineWriteConflict
 HumaDutStateNextProducer HumaDutExLoadReplay HumaDutWbRobEdge HumaDutWbRobTransition.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import HumaDutPipelineLoadReplay HumaDutPipelineLoadChannel HumaDutPipelineLoadPf
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState
 HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqAgAge HumaDutWbRobHistory HumaDutCsrPathIqLoadTag
 HumaDutCsrPathIqLoadSelect HumaDutCsrPathIqLoadPropagate HumaDutNpcDeepLdIqAgDest HumaDutExLoadQueue.
From Huma Require Import HumaDutExLoadTree HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadMux HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadReturn HumaDutPipelineLoadTag HumaDutPipelineLoadGuard.
From Huma Require Import HumaDutPipelineLoadIssued HumaDutPipelineLoadHeld HumaDutPipelineLoadConsensus
 HumaDutNpcDeepLdIqLsuConsistent HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuStable HumaDutArbResults HumaDutExLoadBank.
From Huma Require Import 
 HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex HumaDutPipelineOperandGrant 
 HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute HumaDutPipelineLoadChecker 
 HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker 
 HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain HumaDutNpcDeepLdIqLsuFault 
 HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective HumaDutPipelineStoreBoth 
 HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc 
 HumaDutPipelineLoadReturned HumaDutPipelineDelivery HumaDutPipelineStoreWindow 
 HumaDutStqStaMode HumaDutNpcDeepStaTlbStable HumaDutPipelineLoadWrite 
 HumaDutCsrEvent HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal 
 HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal 
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutPipelineLoadMatch 
 HumaDutPipelineLoadReply HumaDutPipelineLoadBus HumaDutNpcDeepLdWindow 
 HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending 
 HumaDutPipelineLoadEqual HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort 
 HumaDutPipelineLoadDevice HumaDutPipelineLoadForward HumaDutPipelineLoadWordMux 
 HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutNpcDeepLdIqLsuResult 
 HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuBack HumaDutPipelineLoadFormat 
 HumaDutPipelineLoadWordPins HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency 
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol 
 HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport 
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords 
 HumaDutFaultData HumaDutKnownMismatch HumaDutCsrPathExact 
 HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan 
 HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind 
 HumaDutPipelineEpochService HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge 
 HumaDutPipelinePulseEvidence HumaDutPipelinePulseFinal HumaDutPipelinePulseLoad 
 HumaDutArbReplay HumaDutStqFastHistory HumaDutPipelineLoadNormal 
 HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer 
 HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
From Huma Require Import HumaDutLdEnable HumaDutCsrIrq HumaDutPipelineLoadFlushPorts HumaDutPipelineLoadFieldReference HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPf HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutPipelineLoadBoundary HumaDutPipelineLoadReply HumaDutPipelineLoadFormat.
From Huma Require Import HumaDutPipelineLoadTwin HumaDutPipelineLoadPending
 HumaDutPipelineLoadUnique HumaDutNpcDeepLdIqLsuTlCheck HumaDutNpcDeepLdIqLsuPick
 HumaDutNpcDeepLdIqLsuPriority HumaDutExLoadQueue HumaDutPipelineWriteConflict
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdAg HumaDutArbResults.
Module PipelineLoadBits.
Import WbRobRetained.
Definition responses d q:=map (PipelineLoadEqual.payload d) (NpcDeepLdIqLsuPriority.inputs d q).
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
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let a:=Prf.preg old i.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Hypothesis NZ:bitSlice x 7 12<>0.
Lemma exact_ports:NpcDeepLdKeep.state data q=9 ->
 forall y,In y (ArbResults.results data a) <-> In y (responses data q).
Proof.
 intros B y.
 destruct (PipelineLoadFlushIssued.issued _ _ _ _ L E N0 Tr K k b T NZ) as [z M].
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K k b T NZ) as [Q [Sent [Idx [_ A]]]].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 pose proof (proj1 T) as Time.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as J.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ k n a z L NA ltac:(lia) M)) as Pos.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ k n a z q L NA ltac:(lia) M Q (proj1 (andb_prop _ _ Sent)) Idx)) as F.
 assert (Taken:forall r,In r (NpcDeepLdIqLsuPriority.inputs data q) -> ExLoadQueue.take data r=true).
 { intros r W. unfold data,q in *. apply filter_In in W as [I D].
   destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ J ltac:(intros v u H;apply NA;lia) Pos Q Sent B F) as [h [Eq Y]].
   subst k.
   pose proof (PipelineLoadPending.prior _ _ _ _ L h _ ltac:(lia) Q Sent B) as P.
   exact (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ J Q I D Y
     (PipelineLoadUnique.unique _ _ _ _ _ (DutEdge.previous _ _ _ _ J)
      (PipelineLoadPending.exclusive _ _ _ _ L NA h _ ltac:(lia)))). }
 unfold responses. rewrite in_map_iff. split.
 - intro InY. destruct (StateNextProducer.origin _ _ _ _ a y J A InY) as [m H].
   pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as J1.
   assert (N1:StqFastTypeQPlain.no_atomic s (S k)) by (intros u w R;apply NA;lia).
   destruct (PipelineWriteConflict.same _ _ _ _ a n m z y J1 N1 A (or_intror M) H).
   destruct H as [H|H].
   + exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ J1 N1 H M).
   + destruct (NpcDeepLdIqLsuClean.recover _ _ _ _ k n a y q L NA ltac:(lia) H Q (proj1 (andb_prop _ _ Sent)) Idx) as [_ Lane].
     destruct (Frame.at_edge _ _ _ _ J) as [d Obs].
     destruct (NpcDeepLdIqLsuPick.source _ _ _ _ Obs Lane B) as (r&I&F0&Addr&Val).
     assert (W:In r (NpcDeepLdIqLsuPriority.inputs data q)).
     { apply filter_In. split;[exact I|]. unfold NpcDeepLdIqLsuPriority.matches. fold data in F0,Addr. rewrite F0,Addr,Z.eqb_refl. reflexivity. }
     exists r. split;[|exact W]. fold data in Val. unfold ExLoadQueue.response in Val. rewrite (Taken _ W) in Val. exact (eq_sym Val).
 - intros (r&<-&R). unfold data. rewrite (ExLoadReplay.replace_results _ _ _ _ _ J).
   apply (NpcDeepLdIqLsuStable.present _ _ n _).
   exact (PipelineLoadTwin.replicate _ _ _ _ _ _ _ _ J
      (PipelineLoadTwin.recover_packet _ _ _ _ k n a z q L NA ltac:(lia) M Q (proj1 (andb_prop _ _ Sent)) Idx)
      R (Taken _ R)).
Qed.
End Report.
(* Each bit survives the write-port OR exactly when some lane sets it. *)
Lemma driven xs i:Z.testbit (fold_right Z.lor 0 xs) i=true <->
 exists y,In y xs /\ Z.testbit y i=true.
Proof.
 induction xs as [|h xs IH];cbn [fold_right In].
 - rewrite Z.bits_0. split;[discriminate|intros (?&[]&_)].
 - rewrite Z.lor_spec,orb_true_iff,IH. split.
   + intros [H|(y&Y&B)];[exists h|exists y];auto.
   + intros (y&[<-|Y]&B);[now left|right;exists y;auto].
Qed.
Definition accepts (xs:list Z) target:=
 (forall y,In y xs -> Z.lor y target=target) /\
 (~In target xs -> forall i,Z.testbit target i=true ->
   exists y,In y xs /\ Z.testbit y i=true).
Lemma criteria xs ys target:(forall y,In y xs <-> In y ys) ->
 (fold_right Z.lor 0 xs=target <-> accepts ys target).
Proof.
 intro Ports. split.
 - intro Eq. split.
   + intros y Y. apply Z.bits_inj. intro i. rewrite Z.lor_spec.
     destruct (Z.testbit y i) eqn:B;[|reflexivity].
     assert (V:Z.testbit target i=true).
     { rewrite <-Eq. apply driven. exists y. split;[now apply Ports|exact B]. }
     now rewrite V.
   + intros _ i B. rewrite <-Eq in B. apply driven in B as (y&Y&H).
     exists y. split;[now apply Ports|exact H].
 - intros [NoExtra Supply]. apply Z.bits_inj. intro i.
   destruct (Z.testbit target i) eqn:B.
   + apply driven. destruct (in_dec Z.eq_dec target ys) as [I|I].
     * exists target. split;[now apply Ports|exact B].
     * destruct (Supply I i B) as (y&Y&H). exists y. split;[now apply Ports|exact H].
   + destruct (Z.testbit (fold_right Z.lor 0 xs) i) eqn:D;[|reflexivity].
     apply driven in D as (y&Y&H).
     pose proof (f_equal (fun z=>Z.testbit z i) (NoExtra y (proj1 (Ports y) Y))) as C.
     cbn beta in C. rewrite Z.lor_spec,H,B in C. discriminate.
Qed.
Definition check d q target:=target<>0 /\ accepts (responses d q) target.
Lemma nonzero d q target:PipelineLoadEqual.different d q ->
 accepts (responses d q) target -> target<>0.
Proof.
 intros (r&u&R&U&D) [H _] ->. apply D.
 pose proof (H _ (in_map (PipelineLoadEqual.payload d) _ _ R)) as X.
 pose proof (H _ (in_map (PipelineLoadEqual.payload d) _ _ U)) as Y.
 rewrite Z.lor_0_r in X,Y. congruence.
Qed.
Theorem collision_exact init env s j k b target:
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s (S j) -> LdEnable.trap old=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 LoadHistory.loads (LoadHistory.key x)=true ->
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 bitSlice x 7 12<>0 ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 PipelineLoadBoundary.collision d q=true ->
 (PipelineLoadBoundary.merged d (Prf.preg old i)=target <-> check d q target).
Proof.
 intros L i old E N T x K F NZ d q C. unfold PipelineLoadBoundary.collision in C.
 rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in C.
 unfold PipelineLoadBoundary.merged,check.
 refine (iff_trans (criteria _ _ target (exact_ports _ _ _ _ L E N T K k b F NZ (proj1 C))) _).
 split;[intro A;exact (conj (nonzero _ _ _ (proj2 C) A) A)|exact (@proj2 _ _)].
Qed.
End PipelineLoadBits.
