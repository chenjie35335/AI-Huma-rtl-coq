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
From Huma Require Import HumaDutStqFastTypeQBFResponse HumaDutStqFastTypeQBPayloadReady
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore
 HumaDutNpcDeepStaTlbRsReference HumaDutNpcDeepStaTlbPrfMux HumaDutNpcDeepStaTlbOperand
 HumaDutNpcDeepStaTlbDispRetire HumaDutStqStaReg HumaDutPipelineStoreLeaf HumaDutPipelineLoadBase
 HumaDutPipelineLoadPaActual HumaDutMatchPath HumaDutPipelineStoreSample HumaDutStqStaMode HumaDutPtwNextRefFault.
Module PipelineStoreBase.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadRoutes StqWrite.
Lemma recorded env s j i a b k p r v:
 span env s j i a b -> last (sta env s j i) a j k p ->
 (S k<=r<j)%nat -> response env s j i r=Some v ->
 (forall t,(r<t<j)%nat -> response env s j i t=None) ->
 StqStaResult.pa env s j (qid s j i)=v.
Proof.
 intros B [X [W R]] Y A M.
 pose proof (unchanged _ _ _ _ _ _ B) as F. unfold sta in R. unfold response in A,M.
 assert (P:forall t,(r<t<=j)%nat ->
  StqStaResult.pa env s t (qid s j i)=v mod 2^32).
 { intro t. induction t as [|t IH];intro T;[lia|].
   unfold StqStaResult.pa. cbn [StqStaHistory.follow].
   unfold StqStaResult.put at 1. rewrite (F t ltac:(lia)).
   destruct (Nat.eq_dec t r) as [->|N].
   - rewrite A. reflexivity.
   - rewrite (M t ltac:(lia)),(R t ltac:(lia)). apply IH;lia. }
 rewrite (P j ltac:(lia)). unfold StqStaResult.returned in A.
 destruct (StqStaResult.grant _ _) as [h|];[|discriminate]. destruct (flag_of _ _);[|discriminate].
 injection A as Z. rewrite <- Z,Z.mod_mod by lia. reflexivity.
Qed.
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
Let base:=AddMove.version old j i x.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis Safe:PipelineStoreReport.safe env s j.
Let m:=PipelineLoadBase.modulus old i.
Definition harmful:=exists a b,span env s j i a b /\ 0<snd base<128 /\
 exists k l,last (sta env s j i) a j k l /\ PipelinePulseEvidence.hit env s (Nat.pred a) (snd base) k /\
 NpcDeepLdIqNetworks.read (fst(s k)) (snd base) mod m<>StqDataVersion.fetch s base mod m.
Lemma changed:harmful -> PipelineStoreSample.changed env s j.
Proof.
 intros (a&b&B&V&k&l&M&H&D). exists a,b. split;[exact B|]. split;[exact V|].
 exists k,l. split;[exact M|]. split;[exact H|]. intro Eq. apply D. exact (f_equal (fun z=>z mod m) Eq).
Qed.
Lemma sample a b k l:span env s j i a b -> 0<snd base<128 -> last (sta env s j i) a j k l ->
 (StqTrace.pa old q=PipelineStoreBefore.pa env s j <->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd base) mod m=StqDataVersion.fetch s base mod m).
Proof.
 intros B V Last.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
 pose proof (FrontRetired.pending _ _ _ _ P Plain) as Pend.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as T.
 destruct (PipelineStorePorts.decoded _ _ _ _ L E N F I K) as [DX Ty].
 destruct (StqFastTypeQBFResponse.status _ _ _ _ _ L E Plain Pend T ltac:(fold i in DX;rewrite DX;exact K)) as [_ Phys].
 destruct (StqFastTypeQBPayloadReady.latest_response _ _ _ _ _ _ _ _ _ P B Last Phys) as (r&v&Range&Val&Latest).
 destruct (NpcDeepStaTlbSv32.returned _ _ _ _ (qid s j i) v (MatchPath.earlier _ _ _ _ r L ltac:(lia)) Val) as (n&O&G&C&H).
 pose (Sel:=conj O (conj G (conj C Latest))).
 pose proof (PipelineStoreLeaf.mapped _ _ _ _ L E N Ty Safe K a b B k l Last r n Range Sel) as Aligned.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ i P (proj1 (Slots.on_trace _ _ _ _ L)))) as Q.
 change (StqTrace.pa old q) with (StqTrace.pa (fst(s j)) (StqTrace.qid (fst(s j)) i)).
 rewrite (proj1 (proj2 (StqHistory.on_trace _ _ _ _ _ P Q))),
   (proj1 (StqStaHistory.history _ _ _ _ _ P Q)),(StqStaResult.exact_pa _ _ _ _ _ P). change (StqStaResult.pa env s j (StqTrace.qid (fst(s j)) i)) with (StqStaResult.pa env s j (qid s j i)). rewrite
   (recorded _ _ _ _ _ _ _ _ _ _ B Last Range Val Latest),H,(NpcDeepStaTlbMap.match_pa _ _ _ _ _ Aligned).
 rewrite <-(proj1 (PipelineStoreBefore.fields _ _ _ _ L E N0 F I K Safe)),
   (PipelineStorePhysical.address _ _ _ _ L E N F I K Safe),PipelineLoadPaActual.same_page.
 destruct (NpcDeepStaTlbOperand.origin _ _ _ _ _ _ _ _ _ _ _ P Plain B Last Range Sel) as (p&Issued&VA).
 destruct Issued as (Port&_&_&_&t&J&Route&Kind). subst a.
 rewrite VA. unfold NpcDeepStaTlbOperand.total,StqStaReference.sum.
 destruct (NpcDeepStaTlbRsIssue.name _ _ _ _ L E t b k p N B ltac:(lia) Port Route Kind) as [Idx En].
 rewrite (NpcDeepStaTlbPrfMux.source _ _ _ _ _ (MatchPath.earlier _ _ _ _ k P ltac:(lia)) Port).
 unfold NpcDeepStaTlbPrfMux.value_of. rewrite En,Idx.
 fold old i x base. rewrite (proj2 (Z.eqb_neq (snd base) 0) ltac:(lia)).
 rewrite (NpcDeepStaTlbDispRetire.equal _ _ _ _ L E N F I K t b k p Safe B ltac:(lia) Port Route Kind),
   (NpcDeepStaTlbRsReference.base _ _ _ _ L E N F I K Safe),!PipelineLoadBase.reduce.
 apply PipelineLoadBase.cancel. change (PipelineLoadBase.modulus old i<>0). unfold PipelineLoadBase.modulus.
 destruct (StqStaMode.direct old);[discriminate|destruct (PtwRefFault.table _);discriminate].
Qed.
Theorem exact:(PipelineStoreSample.changed env s j -> StqTrace.pa old q=PipelineStoreBefore.pa env s j) <-> ~harmful.
Proof.
 split.
 - intros H Bad. specialize (H (changed Bad)). destruct Bad as (a&b&B&V&k&l&M&_&D).
   exact (D (proj1 (sample _ _ _ _ B V M) H)).
 - intros H (a&b&B&V&k&l&M&Hit&_). apply (proj2 (sample _ _ _ _ B V M)).
   destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s k)) (snd base) mod m)
     (StqDataVersion.fetch s base mod m)) as [Y|D];[exact Y|].
   exfalso. apply H. exists a,b. split;[exact B|]. split;[exact V|]. exists k,l. exact (conj M (conj Hit D)).
Qed.
End Report.
End PipelineStoreBase.
