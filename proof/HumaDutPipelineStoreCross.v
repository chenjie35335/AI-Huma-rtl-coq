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
Module PipelineStoreCross.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqProtocol PipelineWakeFind.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=AddMove.version old j i x.
Let src:=StqDataVersion.rs2 old j i x.
Let size:=2^PipelineStoreBefore.width env s j.
Let modulus:=PipelineLoadBase.modulus old i.
Definition judge t k (v:nat*Z) m:=
 PipelinePulseEvidence.hit env s t (snd v) k ->
 forall h d z,(h<k /\ z<18)%nat -> pulse s t (snd v) h d z -> PipelinePulseOrigin.conflict s h z d ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst v) d (snd v) ->
 PipelineIntegerReplay.merged s (stamp h z) (snd v) mod m=StqDataVersion.fetch s v mod m.
Definition address_ok:=forall a b,span env s j i a b -> 0<snd base<128 ->
 forall k l,last (sta env s j i) a j k l -> judge (Nat.pred a) k base modulus.
Definition data_ok:=forall a b,span env s j i a b -> snd src<>0 ->
 forall k l,last (std s j i) a j k l -> judge (Nat.pred a) k src size.
Lemma accept t k v m:
 (PipelinePulseEvidence.hit env s t (snd v) k ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v) mod m=StqDataVersion.fetch s v mod m) ->
 judge t k v m.
Proof.
 intros F H h d z U P _ [(r&q&_&_&_&_&_&_&_&_&_&_&_&_&R&_) _]. rewrite <-R. exact (F H).
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Let P:=DutEdge.previous _ _ _ _ L.
Let Plain:=StqFastTypeQNoA.plain _ _ _ _ P N.
Let Pend:=FrontRetired.pending _ _ _ _ P Plain.
Lemma verified a b k side m:span env s j i a b -> (a<k /\ S k<j)%nat ->
 let v:=PipelineRegisterReference.version old j i x side in 0<snd v<128 ->
 judge (Nat.pred a) k v m -> PipelinePulseEvidence.hit env s (Nat.pred a) (snd v) k ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v) mod m=StqDataVersion.fetch s v mod m.
Proof.
 intros B T v V Check H. specialize (Check H).
 destruct H as (h&z&r&q&[U [Z [StampEq StampTime]]]&Bounds&Bad&Y&_).
 pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S r)))) q)).
 specialize (Check h d z (conj U Z) Y (PipelinePulseOrigin.found _ _ _ _ _ StampEq StampTime Bounds Bad)).
 destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s k)) (snd v)) (StqDataVersion.fetch s v))
   as [Eq|Diff];[now rewrite Eq|].
 pose proof (proj1 (proj2 B)) as Age. destruct a as [|t];[lia|].
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ P (proj1 B)) as R0.
 assert (Origin:WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t b).
 { exact (conj (conj (proj1 (proj1 R0)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 R0))))) (proj2 R0)). }
 pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 t b k side h d z Origin T V (conj U Z) Y Diff) as C.
 specialize (Check C). destruct C as [(w&f&_&_&_&_&_&_&_&_&_&_&_&_&R&_) _].
 fold old i x v in R. rewrite R. exact Check.
Qed.
Lemma address:PipelineStoreLocal.address_ok env s j <-> address_ok.
Proof.
 split.
 - intros A a b B V k l W. apply accept. intro H.
   destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s k)) (snd base) mod modulus)
     (StqDataVersion.fetch s base mod modulus)) as [Eq|D];[exact Eq|].
   exfalso. apply A. exists a,b. split;[exact B|]. split;[exact V|].
   exists k,l. exact (conj W (conj H D)).
 - intros A (a&b&B&V&k&l&W&H&D). apply D. pose proof (proj1 W) as T.
   destruct (address_hit _ _ _ _ _ _ _ _ _ P B T (proj1 (proj2 W))) as (M&Y&X).
   destruct (NpcDeepStaTlbDispatchVA.dispatch init env s j i a b k l P Plain B ltac:(lia) M Y X) as (t&J&(r&_&_&G)&_).
   pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ G)).
   exact (verified a b k false modulus B ltac:(lia) V (A _ _ B V _ _ W) H).
Qed.
Lemma data:PipelineStoreLocal.data_ok env s j <-> data_ok.
Proof.
 split.
 - intros A a b B V k l W. apply accept. exact (A _ _ B V _ _ W).
 - intros A a b B NZ k l W Hit.
   pose proof (proj1 W) as T.
   pose proof (proj1 (StqFastTypeQBWakeLaunch.dispatched init env s j i a b k l P Plain Pend B W)) as Time.
   assert (Range:0<snd src<128).
   { pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
     pose proof (GprOriginCommit.dispatched _ _ _ _ i L J E
       (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as DX.
     pose proof (StqFastTypeQBWakeName.name _ _ _ _ _ _ _ _ P E J Plain B DX) as X.
     destruct (StqFastTypeQBFProducer.dispatched _ _ _ _ _ _ _ _ _ P Plain Pend B W) as [D O].
     rewrite X in D. fold i x old src in D.
     destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ P Plain B W) as (R&_).
     destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ k P ltac:(lia))) as [d H].
     destruct (StqDataIssue.checked _ R) as [_ [[Tap _] _]].
     pose proof (proj1 (Bus.good_tap _ _ H 7 _ ltac:(lia) Tap)) as Range.
     change (0<=StqDataPrf.tagno (fst(s k)) (StqDataSelect.rf l)<128) in Range.
     rewrite D in Range. change (snd src<>0) in NZ. lia. }
   exact (verified a b k true size B ltac:(lia) Range (A _ _ B NZ _ _ W) Hit).
Qed.
Theorem exact:(PipelineStoreLocal.address_ok env s j /\ PipelineStoreLocal.data_ok env s j) <-> 
 (address_ok /\ data_ok).
Proof. rewrite address,data. reflexivity. Qed.
Let q:=StqTrace.qid old i.
Definition checks:=
 (PipelineStoreBundle.ports s j <-> CsrIrq.arbitration old st /\ address_ok /\ data_ok) /\
 (CsrIrq.arbitration old st ->
   (PhysicalEvent.passes st 21 <-> address_ok) /\
   (PhysicalEvent.passes st 23 <-> data_ok) /\
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>21%nat -> n<>23%nat -> PhysicalEvent.passes st n) /\
   (HumaStore.aligned (StqTrace.func old q) (StqTrace.pa old q mod 4) -> PipelineStoreLocal.bytes env s j (StqTrace.pa old q mod 4)) /\
   (PhysicalEvent.passes st 21 -> PipelineStoreLocal.bytes env s j (PipelineStoreBefore.pa env s j mod 4)) /\
   (address_ok -> data_ok -> PipelineStoreReport.lanes env s j /\ PipelineStoreLocal.retired_lanes env s j)).
Lemma individual:LdEnable.trap old=false -> StqProtocol.stores (LoadHistory.key x)=true -> checks.
Proof.
 intros T K. pose proof (PipelineStoreLocal.individual _ _ _ _ L E N0 T K) as D.
 unfold PipelineStoreLocal.checks in D. rewrite address,data in D. exact D.
Qed.
End Step.
End PipelineStoreCross.
