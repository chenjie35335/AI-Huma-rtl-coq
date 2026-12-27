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
From Huma Require Import HumaDutPipelineStoreWalkOrigin HumaDutPipelineDataMatch
 HumaDutNpcDeepStaTlbDispValue HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbLane HumaDutNpcDeepStaTlbMode HumaDutPipelineClosure HumaDutStqFastTypeStore.
Module PipelineStoreWalkVa.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=AddMove.version old j i x.
Definition page y:=bitSlice ((y+NpcDeepStaTlbDispDecode.displacement x) mod 2^32) 12 32.
Definition risk:=exists t b m p,span env s j i (S t) b /\ last (sta env s j i) (S t) j m p /\
 0<snd base<128 /\ page (NpcDeepLdIqNetworks.read (fst(s m)) (snd base))<>page (StqDataVersion.fetch s base).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma origin (D:StqStaMode.direct old=false) (Permit:PipelineSv32Store.permit old i=true) (No:~risk):
 exists k n,(0<k<j)%nat /\ (n<3)%nat /\ NpcDeepStaTlbMode.valid (fst(s k)) (NpcDeepStaTlbLane.path_at n) /\
 NpcDeepStaTlbRecord.origin s j i k n /\
 PipelineDataMatch.va (fst(s k)) (4+n)%nat=bitSlice (PipelineDataEffective.address env s j) 12 32.
Proof.
 destruct (PipelineStoreWalkOrigin.origin _ _ _ _ L E N T K Permit D)
  as (a&b&m&p&l&k&n&B&M&Issued&R&O&V&Orig&VA).
 destruct Issued as (Port&_&_&_&t&J&Route&Kind). subst a.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 exists k,n. split;[lia|]. split;[exact O|]. split;[exact V|]. split;[exact Orig|].
 rewrite VA. unfold NpcDeepStaTlbOperand.total.
 destruct (NpcDeepStaTlbRsIssue.name _ _ _ _ L E t b m l N B ltac:(lia) Port Route Kind) as [Idx En].
 pose proof (NpcDeepStaTlbDispValue.value init env s j i t b m l P B ltac:(lia) Port Route Kind) as Disp.
 rewrite Disp,(NpcDeepStaTlbPrfMux.source _ _ _ _ _ (MatchPath.earlier _ _ _ _ m P ltac:(lia)) Port).
 unfold NpcDeepStaTlbPrfMux.value_of,PipelineDataEffective.address. rewrite En,Idx. fold old i x base.
 assert (U:LoadHistory.loads (LoadHistory.key x)=false).
 { destruct (LoadHistory.loads _) eqn:Z;[|reflexivity].
   pose proof (StqFastTypeStore.load_opcode _ Z). pose proof (StqFastTypeStore.store_opcode _ K). congruence. }
 rewrite U,Z.add_mod_idemp_r by lia.
 assert (W:0<=NpcDeepStaTlbPrfMux.index (fst(s m)) l<128) by exact (bitSlice_bounds 151 158 _).
 rewrite Idx in W. fold old i x base in W.
 destruct (Z.eqb_spec (snd base) 0) as [Z|Z].
 - unfold StqDataVersion.fetch. rewrite Z. reflexivity.
 - change (page (NpcDeepLdIqNetworks.read (fst(s m)) (snd base))=page (StqDataVersion.fetch s base)).
   destruct (Z.eq_dec (page (NpcDeepLdIqNetworks.read (fst(s m)) (snd base))) (page (StqDataVersion.fetch s base)));[assumption|].
   exfalso. apply No. exists t,b,m,p. split;[exact B|]. split;[exact M|]. split;[lia|assumption].
Qed.
End Trace.
End PipelineStoreWalkVa.
