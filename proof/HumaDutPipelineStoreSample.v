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
Module PipelineStoreSample.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqProtocol.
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
Let q:=StqTrace.qid old i.
Let tag:=snd (StqDataVersion.rs2 old j i x).
Let w:=PipelineStoreBefore.width env s j.
Let ref:=PipelineStoreBefore.operand env s j.
Definition check:=forall a b,span env s j i a b -> tag<>0 ->
 forall k l,last (std s j i) a j k l -> PipelinePulseEvidence.hit env s (Nat.pred a) tag k ->
 NpcDeepLdIqNetworks.read (fst(s k)) tag mod 2^w=ref mod 2^w.
Lemma sample a b k l:span env s j i a b -> tag<>0 -> last (std s j i) a j k l ->
 StqTrace.operand old q mod 2^w=NpcDeepLdIqNetworks.read (fst(s k)) tag mod 2^w.
Proof.
 intros B NZ W.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
 pose proof (FrontRetired.pending _ _ _ _ P Plain) as Pend.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L J E
   (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as DX.
 pose proof (StqFastTypeQBWakeName.name _ _ _ _ _ _ _ _ P E J Plain B DX) as X.
 destruct (StqFastTypeQBFProducer.dispatched _ _ _ _ _ _ _ _ _ P Plain Pend B W) as [D O].
 rewrite X in D,O. fold i x old tag in D,O.
 destruct (StqFastTypeQBStdNormal.matched_issue _ _ _ _ _ _ _ _ _ P Plain B W) as (R&U&_&Y&Z).
 assert (A:0<=w<=32) by (unfold w,PipelineStoreBefore.width,bits;repeat destruct (_=?_);lia).
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ P J)) as Q. fold old i q in Q.
 unfold old at 1. rewrite (proj1 (StqHistory.on_trace _ _ _ _ q P Q)).
 apply (proj2 (StqDataHistory.agreement _ _ _ _ _ w _ P Q A)).
 apply (proj1 (StqDataIssue.equivalent _ _ _ _ _ _ _ P)).
 apply (proj1 (StqDataResolve.equivalent _ _ _ _ _ _ _ P A)).
 refine (StqFastTypeQBHeldReplay.write _ _ _ _ _ _ _ _ _ _ _ P B W Z _).
 pose proof (proj1 W) as Time.
 pose proof (StqDataTag.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lk)) as [d H].
 destruct (StqDataIssue.checked _ R) as [_ [[Tap _] _]].
 pose proof (proj1 (Bus.good_tap _ _ H 7 _ ltac:(lia) Tap)) as Range.
 change (0<=StqDataPrf.tagno (fst(s k)) (StqDataSelect.rf l)<128) in Range.
 rewrite D in Range.
 pose proof (proj1 (proj1 (proj2 (proj1 (proj1 B))) k ltac:(lia))) as Power.
 unfold StqDataProducer.result. cbv zeta. rewrite O,D,(proj2 (Z.eqb_neq _ _) NZ).
 rewrite <- (StqDataProducer.history _ _ _ _ tag Lk ltac:(lia)),
    (StqDataProducer.edge _ _ _ _ tag Lk Power Range),StqDataProducer.forward_value. reflexivity.
Qed.
Theorem exact:(PipelineStoreSplit.std_hit env s j ->
 StqTrace.operand old q mod 2^w=ref mod 2^w) <-> check.
Proof.
 split.
 - intros H a b B Z k l M Hit. rewrite <-(sample _ _ _ _ B Z M).
   apply H. exists a,b. split;[exact B|]. split;[exact Z|]. exists k,l. exact (conj M Hit).
 - intros H (a&b&B&Z&k&l&M&Hit). rewrite (sample _ _ _ _ B Z M). exact (H a b B Z k l M Hit).
Qed.
Let base:=AddMove.version old j i x.
Definition changed:=exists a b,span env s j i a b /\ 0<snd base<128 /\
 exists k l,last (sta env s j i) a j k l /\ PipelinePulseEvidence.hit env s (Nat.pred a) (snd base) k /\
 NpcDeepLdIqNetworks.read (fst(s k)) (snd base)<>StqDataVersion.fetch s base.
Lemma original:changed -> PipelineStoreSplit.sta_hit env s j.
Proof.
 intros (a&b&B&V&k&l&M&H&_). exists a,b. split;[exact B|]. split;[exact V|]. exists k,l. exact (conj M H).
Qed.
Lemma last_time {X} (f:nat->option X) a j0 k p m l:
 last f a j0 k p -> last f a j0 m l -> k=m.
Proof.
 intros [K [U P]] [M [V Q]]. destruct (Nat.lt_trichotomy k m) as [C|[C|C]];[specialize (P (S m) ltac:(lia))| |specialize (Q (S k) ltac:(lia))];congruence.
Qed.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma address:PipelineStoreReport.safe env s j ->
 (PipelineStoreSplit.sta_hit env s j -> StqTrace.pa old q=PipelineStoreBefore.pa env s j) <->
 (changed -> StqTrace.pa old q=PipelineStoreBefore.pa env s j).
Proof.
 intro Safe. split;[intros H C;exact (H (original C))|].
 intros H (a&b&B&V&m&p&M&Hit).
 destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s m)) (snd base)) (StqDataVersion.fetch s base)) as [Eq|Diff].
 2:{ apply H. exists a,b. split;[exact B|]. split;[exact V|]. exists m,p. exact (conj M (conj Hit Diff)). }
 rewrite <-(proj1 (PipelineStoreBefore.fields _ _ _ _ L E N0 F I K Safe)).
 apply (proj1 (PipelineStoreSplit.signals _ _ _ _ L E N0 F I K Safe)).
 apply (NpcDeepStaTlbBase.passes _ _ _ _ L E F I K N Safe).
 intros c d Span h r Last Port Trigger Links k n R Y.
 pose proof (PipelinePulseStore.unique _ _ _ _ _ _ _ _ B Span) as A. subst c.
 pose proof (last_time _ _ _ _ _ _ _ M Last) as U. subst h.
 split.
 - right. intros l Issued.
   refine (NpcDeepStaTlbRsIssue.base _ _ _ _ L E F I K a d m l N Safe Span ltac:(lia) Issued _).
   intro Z. exact Eq.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   exact (NpcDeepStaTlbClosed.translated _ _ _ _ _ _ _ _ _ _ _ L E (StqFastTypeQNoA.plain _ _ _ _ P N)
     (proj2 (PipelineStorePorts.decoded _ _ _ _ L E N F I K)) Span Last R Y).
Qed.
End Report.
End PipelineStoreSample.
