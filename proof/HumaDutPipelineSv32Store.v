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
Module PipelineSv32Store.
Definition permit old i :=
 if StqStaMode.direct old then true else
 PtwDataPermit.pair (bitSlice (WalkNext.data old i) 65 97) (bitSlice (WalkNext.data old i) 0 32)
    (StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege) (word old 235490) true.
Theorem translated old i m :
 StqStaMode.direct old=false ->
 StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege=PtwAccess.PA.mode_code m ->
 let r:=bitSlice (WalkNext.data old i) 65 97 in let y:=bitSlice (WalkNext.data old i) 0 32 in
 (permit old i=true <-> PtwDataPermit.valid r y m (word old 235490) true=true /\
                        PtwRefResult.supported r y=true).
Proof.
 intros D M r y. unfold permit. rewrite D,M,PtwDataPermit.classified. apply andb_true_iff.
Qed.

Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Lemma exact : PipelineDataReport.writable old st i=permit old i.
Proof.
 unfold PipelineDataReport.writable,permit,st. rewrite (PtwDataChild.selected _ _ _ _ L). reflexivity.
Qed.
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem store25 : PhysicalEvent.passes st 25 <->
 PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\ permit old i=true.
Proof.
 rewrite <- exact. apply (PipelineDataReport.store25 _ _ _ _ L E N F I K).
Qed.
Theorem priority n : PipelineFetchReport.accepts old i=true -> FaultData.aligned st ->
 permit old i=true -> (17<=n<=24 \/ 62<=n<=70)%nat ->
 (n=21%nat -> PipelineAddress.response_ok env s j i) ->
 (n=23%nat -> bitSlice x 20 25=0 \/ PipelineStore.supported env s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 rewrite <- exact. exact (PipelineDataReport.priority _ _ _ _ L E N F I K n).
Qed.
End Report.
End PipelineSv32Store.
