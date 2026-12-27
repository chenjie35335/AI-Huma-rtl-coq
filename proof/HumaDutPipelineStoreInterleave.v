From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutArithmetic HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultVector HumaDutFaultFetch HumaDutFaultMemory
 HumaDutFaultSystem HumaDutFaultBranch HumaDutFaultEcall HumaDutSequential HumaDutFetchLine
 HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultPage HumaDutFaultData HumaDutStqProtocol
 HumaDutLoadHistory HumaDutRefinement HumaDutFetchValid.
From Huma Require Import HumaDutPtwNextLineRecords HumaDutPtwNextInputs
 HumaDutWalkNext HumaDutPtwNextRefFault HumaDutPtwNextRefChild HumaDutPtwNextRefRoot
 HumaDutPtwNextPhysical HumaDutPtwNextRefResult HumaDutWalkNextGate HumaDutWalkNextMode
 HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineStoreFault HumaDutPipelineWidth
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutFaultArithmetic
 HumaDutPipelineIntegerReport HumaDutPipelineDirect HumaDutPipelineNormal.
From Huma Require Import HumaDutPipelineEnable HumaDutPipelineStore HumaDutIrqExact
 HumaDutLdEnable HumaDutCsrIrq HumaDutKnownMismatch HumaDutPtwNextAccess HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport
 HumaDutPipelineStorePorts HumaDutPipelineStoreMasks HumaDutLdFault HumaDutStqStaMode
 HumaDutStqWrite HumaDutWalkNextGate HumaDutWalkNextMode HumaDutPtwNextInputs HumaDutWalkNext
 HumaDutPipelineAddress HumaDutPipelineStore HumaDutStqFastTypeQBSingleChecker.
From Huma Require Import HumaDutPtwDataChild HumaDutPipelineDataReport HumaDutPtwNextRefResult.
From Huma Require Import HumaDutPipelineLoadPending HumaDutPipelineStoreReport HumaDutPipelineStoreUnique HumaDutPipelineSv32Store
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutStqDataVersion HumaDutPipelineWakeFind.
From Huma Require Import HumaDutPipelineStorePending HumaDutPipelineWriteInterleave.
Module PipelineStoreInterleave.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion PipelineWakeFind.
Definition needs (test:(nat->IFF)->nat->nat->Prop) env s j i x :=
 let v:=rs2 (fst(s j)) j i x in
 snd v<>0 -> forall t b,span env s j i (S t) b ->
 forall k l,last (std s j i) (S t) j k l ->
 forall p n u,(p<k /\ u<18)%nat -> pulse s t (snd v) p n u ->
 test s (stamp p u) n.
Definition inputs:=needs PipelineWriteInterleave.clear.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Theorem weaken (test:(nat->IFF)->nat->nat->Prop) :
 (forall p n,(p<=S j)%nat -> test s p n -> PipelineLoadPending.clear s p n) ->
 needs test env s j i x -> PipelineStorePending.inputs env s j i x.
Proof.
 intros C A Z t b B k l V p n u P W.
 pose proof (proj1 V) as K. apply C.
 - unfold stamp. destruct (u<?4)%nat;lia.
 - exact (A Z t b B k l V p n u P W).
Qed.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem priority :
 (PipelineStoreReport.safe env s j -> PipelineAddress.response_ok env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros R T. apply (PipelineStorePending.priority _ _ _ _ L N E F I K R).
 intros G B. refine (weaken _ _ (T G B)). intros p n P.
 exact (PipelineWriteInterleave.sufficient _ _ _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ L N) P).
Qed.
End Store.
End PipelineStoreInterleave.
