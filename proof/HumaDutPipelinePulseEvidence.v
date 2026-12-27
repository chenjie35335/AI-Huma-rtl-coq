From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
Module PipelinePulseEvidence.
Import PipelineWakeFind PipelinePulseCheck PipelineLoadHazard WbRobRetained.
Definition hit env (s:nat->IFF) t v k:=
 exists p i j q,(p<k /\ i<18 /\ stamp p i=S(S j) /\ 17<=S(S j))%nat /\ 0<=q<64 /\
 PipelineEpochScan.bad s j q=true /\
 pulse s t v p (Z.to_nat (LdOwnerRead.index (fst(s(S(S j)))) q)) i /\
 (incident env s j q \/ (wraps env s j q /\ PipelineEpochScan.scan s q j=true /\ PipelineEpochService.delay s j)).
Lemma exact_hit init env s h t v k:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (k<=h)%nat ->
 (check s t v k=true <-> ~hit env s t v k).
Proof.
 intros L N T. rewrite exact_check. split.
 - intros C (p&i&j&q&[P [I [A B]]]&Q&D&W&_).
   unfold PipelineEpochScan.bad in D;cbv zeta in D.
   rewrite !andb_true_iff,Z.eqb_eq,conflict_spec in D. destruct D as [[V G] D].
   specialize (C p _ i (conj P I) W ltac:(lia)). rewrite A in C.
   refine (C q Q V _ G D). unfold LdOwnerRead.index.
   rewrite Z2Nat.id;[reflexivity|apply Z.mod_pos_bound;lia].
 - intros H p n i R W B q Q V X G D. apply H.
   assert (U:(stamp p i<=h)%nat) by (unfold stamp;destruct (i<?4)%nat;lia).
   destruct (stamp p i) as [|[|j]] eqn:A;try lia.
   exists p,i,j,q. split;[lia|]. split;[exact Q|]. split.
   + unfold PipelineEpochScan.bad;cbv zeta. rewrite !andb_true_iff,Z.eqb_eq,conflict_spec. auto.
   + rewrite X,Nat2Z.id. split;[exact W|].
     pose proof (prefix _ _ _ _ (S(S j)) L U) as K.
     destruct (PipelineLoadHazard.trace init env s j q K ltac:(intros a b Y;apply N;lia) Q V G D)
       as [F [M|Z]].
     * left. exact (conj V (conj G (conj D (conj F M)))).
     * right. assert (Y:wraps env s j q) by exact (conj V (conj G (conj F Z))).
       pose proof (DutEdge.previous _ _ _ _ K) as P.
       assert (J:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b C;apply N;lia).
       exact (conj Y (conj (PipelineEpochScan.found _ _ _ _ _ P J Q Y)
        (PipelineEpochService.necessary _ _ _ _ _ P J Q Y))).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=snd (AddMove.version old j i x).
Let payload:=snd (StqDataVersion.rs2 old j i x).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition store_fault:=exists a b,span env s j i a b /\
 ((0<base<128 /\ exists k l,last (sta env s j i) a j k l /\ hit env s (Nat.pred a) base k) \/
  (payload<>0 /\ exists k l,last (std s j i) a j k l /\ hit env s (Nat.pred a) payload k)).
Lemma version t v k:(k<j)%nat -> (check s t v k=true <-> ~hit env s t v k).
Proof.
 intro H. exact (exact_hit _ _ _ _ t v k L (StqFastTypeQNoA.plain _ _ _ _ L N0) ltac:(lia)).
Qed.
Lemma stores: ~store_fault <-> PipelinePulseRetire.store_checks env s j.
Proof.
 split.
 - intros A a b U. split;intros V k l M;apply (version _ _ k ltac:(pose proof (proj1 M);lia));
   intro H; apply A;exists a,b;(split;[exact U|]).
   + left. split;[exact V|exists k,l;auto].
   + right. split;[exact V|exists k,l;auto].
 - intros C (a&b&U&[[V (k&l&M&H)]|[V (k&l&M&H)]]).
   + exact (proj1 (version _ _ k ltac:(pose proof (proj1 M);lia)) (proj1 (C a b U) V k l M) H).
   + exact (proj1 (version _ _ k ltac:(pose proof (proj1 M);lia)) (proj2 (C a b U) V k l M) H).
Qed.
Theorem store:StqProtocol.stores (LoadHistory.key x)=true ->
 PipelineWalk.request env s j i x ->
 (PipelineStoreChecker.ready env s j -> ~store_fault) ->
 (PhysicalChecker.checked st /\ PipelineStoreReport.lanes env s j <->
  PipelineStoreReport.safe env s j /\ ~KnownMismatch.seip env s j i).
Proof.
 intros K W C. rewrite <- (KnownMismatch.seip_iff env s j i).
 assert (P:PipelineStoreChecker.ready env s j ->
  PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j).
 { intro R. exact (proj2 (PipelinePulseRetire.store _ _ _ _ L E N0 F I K
    (fun _=>proj1 stores (C R))) (proj1 R)). }
 assert (B:PhysicalChecker.checked st <-> PipelineStoreChecker.ready env s j).
 { apply (PipelineStoreChecker.assemble _ _ _ _ L E N0 F I K).
   intro R. exact (conj (proj1 (P R)) (PipelineWalk.memory _ _ _ _ L E N W)). }
 split;[intros [X _];exact (proj1 B X)|intro R;exact (conj (proj2 B R) (proj2 (P R)))].
Qed.
Definition load_fault:=exists k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 exists h a,ExLoadAgHistory.paired s k (ExLoadAgIssue.slot (fst(s k)) b) (S h) a /\
 base<>0 /\ hit env s h base (Nat.pred a).
Lemma loads:~load_fault <-> PipelinePulseRetire.load_checks env s j.
Proof.
 split.
 - intros H k b A q h a B V.
   apply (version h base (Nat.pred a) ltac:(pose proof (proj1 A);pose proof (proj1 (proj2 (proj2 B)));lia)).
   intro D. apply H. exists k,b. split;[exact A|exists h,a;auto].
 - intros C (k&b&A&h&a&B&V&D).
   exact (proj1 (version h base (Nat.pred a) ltac:(pose proof (proj1 A);
    pose proof (proj1 (proj2 (proj2 B)));lia)) (C k b A h a B V) D).
Qed.
Theorem load:LoadHistory.loads (LoadHistory.key x)=true ->
 PipelineWalk.request env s j i x ->
 (PipelineLoadChecker.ready env s j -> ~load_fault) ->
 (PipelineLoadChecker.ready env s j -> bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadReport.safe env s j /\ ~KnownMismatch.seip env s j i).
Proof.
 intros K W C D. rewrite <- (KnownMismatch.seip_iff env s j i).
 apply (PipelineLoadChecker.checker _ _ _ _ L E N F I K). intro R.
 pose proof (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K (proj1 R) (proj1 loads (C R))) as A.
 split;[exact (PipelineLoadWindow.origin _ _ _ _ L E N0 F I K (proj1 R) A)|].
 split;[|exact (PipelineWalk.memory _ _ _ _ L E N W)].
 intro NZ. exact (proj2 (PipelineLoadChosen.data _ _ _ _ L E N F I K (proj1 R)
   (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K (PipelineLoadReturned.reduce _ _ _ _ L N0
    (PipelineLoadWindow.discharge _ _ _ _ L E N0 F I K A)))) (D R NZ) NZ).
Qed.
End Report.
End PipelinePulseEvidence.
