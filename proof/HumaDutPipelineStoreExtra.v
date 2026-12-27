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
Module PipelineStoreExtra.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqProtocol PipelineWakeFind.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=AddMove.version old j i x.
Let src:=StqDataVersion.rs2 old j i x.
Definition judge t k (v:nat*Z) w:=
 PipelinePulseEvidence.hit env s t (snd v) k ->
 forall h d z,(h<k /\ z<18)%nat -> pulse s t (snd v) h d z -> PipelinePulseOrigin.conflict s h z d ->
 PipelineIntegerWbCross.changed s (stamp h z) k (fst v) d (snd v) ->
 ~PipelineIntegerWbBits.extra s (stamp h z) v w.
Definition address_ok:=forall a b,span env s j i a b -> 0<snd base<128 ->
 forall k l,last (sta env s j i) a j k l ->
 judge (Nat.pred a) k base (PipelineIntegerWbBits.address old i).
Definition data_ok:=forall a b,span env s j i a b -> snd src<>0 ->
 forall k l,last (std s j i) a j k l ->
 judge (Nat.pred a) k src (PipelineStoreBefore.width env s j).
Lemma replace t k v w:snd v<>0 -> 0<=w ->
 (PipelineStoreCross.judge env s t k v (2^w) <-> judge t k v w).
Proof.
 intros X W. split;intros J Y h d z T P G C;specialize (J Y h d z T P G C).
 - exact (proj1 (PipelineIntegerWbBits.equal_iff _ _ _ _ _ _ X W C) J).
 - exact (proj2 (PipelineIntegerWbBits.equal_iff _ _ _ _ _ _ X W C) J).
Qed.
Lemma address:PipelineStoreCross.address_ok env s j <-> address_ok.
Proof.
 unfold PipelineStoreCross.address_ok. fold old i x base. rewrite PipelineIntegerWbBits.modulus.
 split;intros J a b B R k l T;specialize (J a b B R k l T).
 - exact (proj1 (replace _ _ base _ ltac:(lia) (PipelineIntegerWbBits.addr_width old i)) J).
 - exact (proj2 (replace _ _ base _ ltac:(lia) (PipelineIntegerWbBits.addr_width old i)) J).
Qed.
Lemma data:PipelineStoreCross.data_ok env s j <-> data_ok.
Proof.
 split;intros J a b B R k l T;specialize (J a b B R k l T).
 - exact (proj1 (replace _ _ src _ R (PipelineIntegerWbBits.data_width env s j)) J).
 - exact (proj2 (replace _ _ src _ R (PipelineIntegerWbBits.data_width env s j)) J).
Qed.
Theorem exact:(PipelineStoreCross.address_ok env s j /\ PipelineStoreCross.data_ok env s j) <->
 (address_ok /\ data_ok).
Proof. rewrite address,data. reflexivity. Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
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
 intros T K. pose proof (PipelineStoreCross.individual _ _ _ _ L E N0 T K) as D.
 unfold PipelineStoreCross.checks in D. rewrite address,data in D. exact D.
Qed.
End Step.
End PipelineStoreExtra.
