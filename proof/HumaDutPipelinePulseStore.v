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
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal HumaDutPipelineStorePorts
 HumaDutFrontRetired HumaDutMatchReplay HumaDutStqFastTypeQOwned HumaDutRobDoneHistory.
Module PipelinePulseStore.
Import PipelinePulseEvidence StqFastTypeQBPayload StqFastTypeQBPayloadAge PipelinePulseCheck.
Lemma unique env s j i a b c d:span env s j i a b -> span env s j i c d -> a=c.
Proof.
 intros [[[A [_ U]] [B _]] _] [[[C [_ V]] [D _]] _].
 destruct (Nat.lt_trichotomy a c) as [T|[T|T]];[specialize (U c ltac:(lia))| |specialize (V a ltac:(lia))];congruence.
Qed.
Lemma final {X} (f:nat->option X) a j:
 (exists k p,last f a j k p) \/ (forall t,(a<t<j)%nat -> f t=None).
Proof.
 induction j as [|j IH];[right;intros;lia|].
 destruct (le_dec j a);[right;intros;lia|].
 destruct (f j) eqn:F.
 - left. exists (Nat.pred j),x. split;[lia|]. rewrite Nat.succ_pred by lia. split;[exact F|intros;lia].
 - destruct IH as [(k&p&T&W&U)|U].
   + left. exists k,p. split;[lia|]. split;[exact W|].
     intros t R. destruct (Nat.eq_dec t j);[congruence|apply U;lia].
   + right. intros t R. destruct (Nat.eq_dec t j);[congruence|apply U;lia].
Qed.
Lemma same {X} (f:nat->option X) a j k p r q:last f a j k p -> last f a j r q -> k=r.
Proof.
 intros [T [A U]] [R [B V]].
 destruct (Nat.lt_trichotomy k r) as [H|[H|H]];[specialize (U (S r) ltac:(lia))| |specialize (V (S k) ltac:(lia))];congruence.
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
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma actual:exists a b,span env s j i a b.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as U.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 pose proof (proj1 (PipelineStorePorts.decoded _ _ _ _ L E N F I K)) as Y. fold i x in Y.
 apply (StqFastTypeQBPayload.lifetime _ _ _ _ _ L E U (FrontRetired.pending _ _ _ _ P U) T).
 now rewrite Y.
Qed.
Lemma operand {X} (f:nat->option X) a v:
 (exists k l,last f a j k l /\ hit env s (Nat.pred a) v k) \/
 (forall k l,last f a j k l -> check s (Nat.pred a) v k=true).
Proof.
 destruct (final f a j) as [(k&l&A)|B].
 - destruct (check s (Nat.pred a) v k) eqn:C.
   + right. intros r q G. now rewrite <- (same _ _ _ _ _ _ _ A G).
   + left. exists k,l. split;[exact A|]. apply (PipelinePulseFinal.locate init env s j L N0);
       [pose proof (proj1 A);lia|exact C].
 - right. intros k l [T [W _]]. specialize (B (S k) ltac:(lia)). congruence.
Qed.
Lemma decide:store_fault env s j \/ PipelinePulseRetire.store_checks env s j.
Proof.
 destruct actual as (a&b&A).
 assert (B:(0<base<128 /\ exists k l,last (sta env s j i) a j k l /\ hit env s (Nat.pred a) base k)
  \/ (0<base<128 -> forall k l,last (sta env s j i) a j k l -> check s (Nat.pred a) base k=true)).
 { destruct (Z_lt_dec 0 base),(Z_lt_dec base 128);try (right;intros;lia).
   destruct (operand (sta env s j i) a base);[left;auto|right;auto]. }
 destruct B as [B|B];[left;exists a,b;exact (conj A (or_introl B))|].
 assert (D:(payload<>0 /\ exists k l,last (std s j i) a j k l /\ hit env s (Nat.pred a) payload k)
  \/ (payload<>0 -> forall k l,last (std s j i) a j k l -> check s (Nat.pred a) payload k=true)).
 { destruct (Z.eq_dec payload 0);[right;congruence|].
   destruct (operand (std s j i) a payload);[left;auto|right;auto]. }
 destruct D as [D|D];[left;exists a,b;exact (conj A (or_intror D))|].
 right. intros c d U. rewrite <- (unique _ _ _ _ _ _ _ _ A U). exact (conj B D).
Qed.
Theorem priority:store_fault env s j \/
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 destruct decide as [B|B];[now left|right].
 exact (PipelinePulseRetire.store _ _ _ _ L E N0 F I K (fun _=>B)).
Qed.
Theorem classify:PipelineWalk.request env s j i x ->
 store_fault env s j \/ (PhysicalChecker.checked st /\ PipelineStoreReport.lanes env s j <->
 PipelineStoreReport.safe env s j /\ ~KnownMismatch.seip env s j i).
Proof.
 intro W. destruct decide as [B|B];[now left|right].
 exact (PipelinePulseEvidence.store _ _ _ _ L E N0 F I K W
    (fun _=>proj2 (PipelinePulseEvidence.stores init env s j L N0) B)).
Qed.
End Report.
End PipelinePulseStore.
