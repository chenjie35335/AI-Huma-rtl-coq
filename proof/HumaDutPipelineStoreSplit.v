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
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineConsumer
 HumaDutPipelinePulseStore HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutWalkNextMode HumaDutWalkTrace HumaDutCsrIrq HumaDutLdEnable HumaDutTrapNextEpc.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank0
  HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutEdgeRetire HumaDutCapture HumaDutCapture0 HumaDutCapture1 HumaDutCapture2
  HumaDutCapture3 HumaDutWb HumaDutWbSelect HumaDutStoreTrace HumaDutPc
  HumaDutCsrTrace HumaDutCsrEvent HumaStore LatestVisibleWrite.
From Huma Require Import HumaDutPriority HumaDutCommit HumaDutEdge HumaDutFrame
  HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress.
Import Bus Capture.
From Huma Require Import HumaDutStqTrace HumaDutStore HumaDutLoadCore.

From Huma Require Import HumaDutPipelineStoreReverse HumaDutPipelineStoreWalk HumaDutPipelineStoreMasks
 HumaDutStoreBus HumaDutStoreTrace HumaDutStore HumaDutGuard.
From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbVaddr HumaDutNpcDeepStaTlbDispatchVA
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaRequest HumaDutStqStaFields
 HumaDutStqStaReg HumaDutStqStaReference HumaDutSeqCompare HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepStaTlbOperand HumaDutNpcDeepStaTlbDispRetire.
From Huma Require Import HumaDutNpcDeepStaTlbBase HumaDutNpcDeepStaTlbRsIssue HumaDutPipelineWakeSource
 HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepStaTlbRsNames
 HumaDutNpcDeepStaTlbPrfMux HumaDutMatchPath HumaDutAddMove HumaDutStqDataVersion HumaDutStq.
From Huma Require Import HumaDutPipelineStoreWinner HumaDutPipelineStoreRound
 HumaDutPipelineWakeFind HumaDutPipelineWriteStall HumaDutNpcDeepStaTlbBusyStore.
From Huma Require Import HumaDutNpcDeepStaTlbClosed HumaDutPipelineStorePorts.
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineStore HumaDutPipelineWakeStore
 HumaDutNpcDeepStaTlbBase HumaDutStateNextLocal HumaDutStqDataTag.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelinePulseRetire HumaDutPipelineStoreExact HumaDutPipelinePulseCheck HumaDutPipelineStoreBoth.
Module PipelineStoreSplit.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge PipelinePulseEvidence.
Definition address old st i := StqTrace.pa old (StqTrace.qid old i)=LoadAddress.address st.
Definition data old st i := let w:=StoreDecode.size st in
 StqTrace.operand old (StqTrace.qid old i) mod 2^w=StoreDecodeData.rs2 st mod 2^w.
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
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.


Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let base:=snd (AddMove.version old j i x).
Let payload:=snd (StqDataVersion.rs2 old j i x).
Definition sta_hit:=exists a b,span env s j i a b /\ 0<base<128 /\
 exists k l,last (sta env s j i) a j k l /\ hit env s (Nat.pred a) base k.
Definition std_hit:=exists a b,span env s j i a b /\ payload<>0 /\
 exists k l,last (std s j i) a j k l /\ hit env s (Nat.pred a) payload k.
Definition conditions:=(sta_hit -> address old st i) /\ (std_hit -> data old st i).
Lemma signals : PipelineStoreReport.safe env s j ->
 (PhysicalEvent.passes st 21 -> address old st i) /\ (PhysicalEvent.passes st 23 -> data old st i).
Proof.
 intro G. destruct (PipelineStoreExact.individual _ _ _ _ L E N0 F I K G) as [A D].
 exact (conj (proj1 A) (proj1 D)).
Qed.
Lemma decide : (sta_hit \/ PipelineStoreBoth.inputs env s j i) /\
 (std_hit \/ PipelineStoreBoth.data env s j).
Proof.
 destruct (PipelinePulseStore.actual _ _ _ _ L E N0 F I K) as (a&b&A).
 split.
 - assert (B:(0<base<128 /\ exists k l,last (sta env s j i) a j k l /\ hit env s (Nat.pred a) base k)
  \/ (0<base<128 -> forall k l,last (sta env s j i) a j k l -> PipelinePulseCheck.check s (Nat.pred a) base k=true)).
   { destruct (Z_lt_dec 0 base),(Z_lt_dec base 128);try (right;intros;lia).
     destruct (PipelinePulseStore.operand _ _ _ _ L N0 (sta env s j i) a base);[left;auto|right;auto]. }
   destruct B as [B|B];[left;exists a,b;exact (conj A B)|].
   right. intros c d U k l M _ _ _ _ _ _ _ v V. apply PipelinePulseRetire.checked.
   rewrite <- (PipelinePulseStore.unique _ _ _ _ _ _ _ _ A U) in M|-*. exact (B V k l M).
 - destruct (Z.eq_dec payload 0) as [Z|Z];[right;intro NZ;contradiction|].
   destruct (PipelinePulseStore.operand _ _ _ _ L N0 (std s j i) a payload) as [B|B].
   + left;exists a,b;exact (conj A (conj Z B)).
   + right. intros _ t c U k l M. apply PipelinePulseRetire.checked.
     rewrite (PipelinePulseStore.unique _ _ _ _ _ _ _ _ A U) in B. exact (B k l M).
Qed.
Lemma supported : PipelineStoreBoth.data env s j ->
 bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x.
Proof.
 intro D. destruct (Z.eq_dec (bitSlice x 20 25) 0) as [Z|Z];[left;exact Z|].
   right. left;right;right;right. unfold PipelineWakeStore.inputs. cbv zeta.
   intros NZ. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as Plain. split;[exact Plain|].
 intros t b B k l V p n u P Y.
 pose proof (proj1 V) as Time.
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [Q|Q].
   - destruct Y as (_&_&_&_&_&Own).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S p)) L ltac:(lia))
      (proj1 (proj1 (Own (S(S p)) ltac:(lia))))).
   - exact (proj1 (proj1 (proj2 (proj1 (proj1 B))) (S p) ltac:(lia))). }
 destruct (PipelineWakeFind.selected init env s (S j) t _ p n u L Plain ltac:(lia) Power (proj2 P) Y)
   as [T [_ [z M]]].
 apply (NpcDeepStaTlbBusyEffective.permit init env s (S j) (PipelineWakeFind.stamp p u) n _ z L Plain ltac:(lia) M).
 apply (PipelineStoreBoth.resolve _ _ _ _ L N0);[lia|exact (D NZ t b B k l V p n u P Y)].
Qed.

Lemma individual:PipelineStoreReport.safe env s j ->
 (PhysicalEvent.passes st 21 <-> (sta_hit -> address old st i)) /\
 (PhysicalEvent.passes st 23 <-> (std_hit -> data old st i)).
Proof.
 intro G. destruct decide as [R Y].
 destruct (PipelineStoreExact.individual _ _ _ _ L E N0 F I K G) as [U V].
 split;split.
 - intros P _. exact (proj1 U P).
 - intro A. destruct R as [R|R];[exact (proj2 U (A R))|].
   pose proof (DutEdge.previous _ _ _ _ L) as J.
   exact (NpcDeepStaTlbRetire.passes _ _ _ _ L K E F I N G
    (NpcDeepStaTlbOperand.reduce _ _ _ _ _ J (StqFastTypeQNoA.plain _ _ _ _ J N)
     (NpcDeepStaTlbBase.reduce _ _ _ _ L E F I K N G
      (NpcDeepStaTlbBusyStore.reduce _ _ _ _ L E F I K N0 G
       (PipelineStoreBoth.reduce _ _ _ _ L E F I K N0 R))))).
 - intros P _. exact (proj1 V P).
 - intro D. destruct Y as [Y|Y];[exact (proj2 V (D Y))|]. destruct G as (Ft&Al&Pr).
   exact (PipelineSv32Store.priority _ _ _ _ L E N F I K 23 Ft Al Pr ltac:(lia)
     ltac:(discriminate) (fun _=>supported Y)).
Qed.
Lemma sufficient: PipelineStoreReport.safe env s j -> conditions -> PipelineStoreExact.agree old st i.
Proof.
 intros G [A D]. destruct (individual G) as [U V].
 exact (proj1 (PipelineStoreExact.signals _ _ _ _ L E N0 F I K G) (conj (proj2 U A) (proj2 V D))).
Qed.
Theorem exact: PipelineStoreReport.safe env s j ->
 (PipelinePulseEvidence.store_fault env s j -> PipelineStoreExact.agree old st i) <-> conditions.
Proof.
 intro G. split.
 - intro Q. split;intros (a&b&U&W).
   + exact (proj1 (Q (ex_intro _ a (ex_intro _ b (conj U (or_introl W)))))).
   + exact (proj2 (Q (ex_intro _ a (ex_intro _ b (conj U (or_intror W)))))).
 - intros C _. exact (sufficient G C).
Qed.
Theorem checker:PhysicalChecker.checked st <->
 PipelineStoreChecker.ready env s j /\ WalkMode.records old st i /\ conditions.
Proof.
 pose proof (PipelineStoreExact.checker _ _ _ _ L E N0 F I K) as Z.
 fold st old i in Z. rewrite Z. split.
 - intros [R [W A]]. exact (conj R (conj W (conj (fun _=>proj1 A) (fun _=>proj2 A)))).
 - intros [R [W C]]. exact (conj R (conj W (sufficient (proj1 R) C))).
Qed.
End Report.
End PipelineStoreSplit.
