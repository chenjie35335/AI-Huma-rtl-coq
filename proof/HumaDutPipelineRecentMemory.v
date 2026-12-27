From Huma Require Import HumaDutPipelineIntegerWbBits HumaDutPipelineStoreCross.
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
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLoadDecode.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutStqWrite HumaDutPipelineAddress HumaDutPipelineStore
 HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutStqTrace HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaResult
 HumaDutStqStaWitness HumaDutStqFastTypeQBFPacket HumaDutFrontRetired HumaDutMatchReplay
 HumaDutLoadAddress HumaDutStqFastPayload HumaDutStoreDecode HumaDutStqFastOutputs HumaDutEdgeRetire
 HumaDutStoreLanes HumaStore.
From Huma Require Import HumaDutStqFastTypeQBHeldChecker HumaDutStoreDecodeData HumaDutMemStep HumaDutStqWrite.
From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreReport
 HumaDutPipelineStoreExact HumaDutPipelineStoreChecker HumaDutPipelineOrdinaryExact
 HumaDutPipelineSv32Store HumaDutPipelineClosure HumaDutChecker.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutPipelinePulseStore
 HumaDutPipelinePulseEvidence HumaDutPipelineStoreControl HumaDutPipelineRegular
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent HumaDutIrqExact HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineStoreBundle HumaDutPipelineStoreSplit.
From Huma Require Import HumaDutPipelineStorePhysical HumaDutPipelineDataEffective
 HumaDutStqStaReference HumaDutStqDataVersion HumaDutPipelineWidth HumaDutPipelineStoreMasks
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutReadRoute HumaDutLoadDecode
 HumaDutCapture HumaDutCapture0 HumaDutReadTrace HumaDutRs2 HumaDutNoWrite HumaDutSequential HumaDutFetchLine HumaDutLoadFetch.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBHeldReplay HumaDutStqFastTypeQBStdNormal
 HumaDutStqFastTypeQBWakeName HumaDutStqFastTypeQBFProducer HumaDutStqDataHistory HumaDutStqDataResolve
 HumaDutStqDataProducer HumaDutStqDataIssue HumaDutStqDataPrf HumaDutStqDataSelect HumaDutStqHistory
 HumaDutStqTrace HumaDutStqWrite HumaDutPipelineStorePorts HumaDutPipelinePulseEvidence
 HumaDutNpcDeepLdIqNetworks HumaDutStqDataTag HumaDutFrontRetired HumaDutPipelineStoreBefore.
From Huma Require Import HumaDutSharedIssue HumaDutGprOriginCommit.
From Huma Require Import HumaDutNpcDeepStaTlbRsIssue HumaDutNpcDeepStaTlbBase
 HumaDutNpcDeepStaTlbClosed HumaDutPipelinePulseStore HumaDutAddMove HumaDutPipelineOperandGrant.
From Huma Require Import HumaDutPipelineStoreBase HumaDutPipelineLoadBase HumaDutPipelineStoreLocal
 HumaDutPipelineStoreSample HumaDutPipelineWakeFind HumaDutPipelineIntegerReplay HumaDutPipelineIntegerCross
 HumaDutPipelineRegisterReference HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical
 HumaDutStqFastTypeQBWakeLaunch HumaDutNpcDeepStaTlbDispatchVA HumaDutStqFastTypeQBWidthHistory
 HumaDutLdOwnerRead HumaStore.
From Huma Require Import HumaDutPipelineImmSaturated HumaDutPipelineLoadExtra HumaDutPipelineStoreExtra
 HumaDutPipelineIntegerReplay HumaDutPipelineDualDecide HumaDutPipelineEpochScan HumaDutPipelinePulseCheck
 HumaDutArbResults HumaDutStqDataVersion HumaDutPipelineStoreBefore HumaDutAddMove HumaDutStqFastTypeStore
 HumaDutGprPositiveLookup HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutPipelineRecentValue HumaDutPipelineConsumer HumaDutNpcDeepLdIqNetworks
 HumaDutStqFastTypeQNoA HumaDutPipelineClosure.
Module PipelineRecentMemory.
Import PipelineIntegerReplay PipelineIntegerWbBits PipelineRecentValue PipelineWakeFind.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let v b:=PipelineRegisterReference.version old j i x b.
Definition stable b w:=alternate s (v b) mod 2^w=?StqDataVersion.fetch s (v b) mod 2^w.
Definition closed:=
 ((x mod 128=?3) || ((x mod 128=?35) && stable true (PipelineStoreBefore.width env s j))) &&
 stable false (address old i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Lemma covered b w t k h d z:stable b w=true -> 0<=w -> snd (v b)<>0 ->
 PipelineConsumer.source env s j t (snd (v b)) k ->
 (S k<j /\ h<k /\ z<18 /\ 17<=stamp h z)%nat -> pulse s t (snd (v b)) h d z ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst (v b)) d (snd (v b)) ->
 ~extra s (stamp h z) (v b) w.
Proof.
 intros M W NZ R U Y C.
 apply (proj1 (equal_iff s _ _ _ _ _ NZ W C)).
 pose proof (PipelineRecentValue.value _ _ _ _ L E N t d h z k b R U Y C) as D.
 destruct C as (_&_&u&q&_&_&_&Read&_). unfold stable in M. apply Z.eqb_eq in M.
 rewrite <-Read. exact (eq_trans (f_equal (fun n=>n mod 2^w) D) M).
Qed.
Theorem clear:closed=true -> PipelineImmRisk.consumers env s j.
Proof.
 unfold closed. rewrite andb_true_iff,orb_true_iff,andb_true_iff,!Z.eqb_eq.
 intros [C M].
 assert (O:x mod 128=3 \/ x mod 128=35) by tauto.
 unfold PipelineImmRisk.consumers;cbv zeta;fold i x.
 split;[intro K;unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in K;lia|].
 split;[intros [Z0 _];unfold NpcDeepVector.legal in Z0;lia|].
 split;intro K.
 - split.
   + intros a b B V k l U _ h d z P Y [Time _] G.
     exact (covered false _ (Nat.pred a) k h d z M (addr_width _ _)
       (fun X=>Z.lt_neq _ _ (proj1 V) (eq_sym X))
       (PipelineConsumer.address env s j a b k l K B V U) (conj (proj2 (proj1 U)) (conj (proj1 P) (conj (proj2 P) Time))) Y G).
   + destruct C as [Bad|[_ F]];[pose proof (StqFastTypeStore.store_opcode _ K);lia|].
     intros a b B V k l U _ h d z P Y [Time _] G.
     exact (covered true _ (Nat.pred a) k h d z F (data_width _ _ _) V
       (PipelineConsumer.payload env s j a b k l K B V U) (conj (proj2 (proj1 U)) (conj (proj1 P) (conj (proj2 P) Time))) Y G).
 - intros (k&b&t&a&m&l&R&V&_&h&d&z&P&Y&[Time _]&G&X).
   pose proof R as [[J _] [[_ [_ [Age _]]] _]].
   exact (covered false _ t (Nat.pred a) h d z M (addr_width _ _) V
     (PipelineConsumer.load_base env s j k b t a m l K R V) ltac:(lia) Y G X).
Qed.
Theorem exact:PipelineImmRisk.consumers env s j <->
 (closed=false -> PipelineImmRisk.consumers env s j).
Proof.
 split;[auto|]. intro H. destruct closed eqn:C;[exact (clear C)|exact (H eq_refl)].
Qed.
End Trace.
End PipelineRecentMemory.
