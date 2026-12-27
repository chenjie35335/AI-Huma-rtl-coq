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
From Huma Require Import HumaDutPipelineFetchReport HumaDutWalkNextRef HumaDutWalkNextPa
 HumaDutPtwNextQuery HumaWalkChecker.
From Huma Require Import HumaDutPipelineFetchExact HumaDutPtwDataFlags HumaDutLoadAddress.
From Huma Require Import HumaDutPipelineTrapFence HumaDutPipelineZicsrPermit HumaDutStqStaMode
 HumaDutLoadHistory HumaDutLoadDecode HumaDutLdClass HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA HumaDutPipelineFetchFault HumaDutPipelineFetchBypass.
From Huma Require Import HumaDutPipelineWalkRequest HumaDutPipelineDataExact HumaDutWalkNextMode
 HumaDutLoadAddress HumaDutPipelineZicsrWalk HumaDutPipelineWalkContract HumaDutPipelineStable
 HumaDutChecker HumaDutStoreRetirement.
From Huma Require Import HumaDutPipelineDataEffective.
Module PipelineWalkReport.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis I:CsrIrq.taken old=false.
Definition report:=
 (PtwLineRecords.enabled old=true -> PipelineFetchFault.translated_record old i) /\
 (PipelineWalkRequest.request old i x (PipelineDataEffective.address env s j) -> PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Lemma exact:WalkMode.records old st i <-> report.
Proof.
 unfold old,st,i,report,x. rewrite (PipelineDataEffective.exact _ _ _ _ L E N),
   (PipelineWalkRequest.fetch _ _ _ _ L E N).
 setoid_rewrite (PipelineWalkRequest.data _ _ _ _ L E N Arb I). tauto.
Qed.
Theorem necessary:PhysicalChecker.checked st -> report.
Proof.
 intro C. apply (proj1 exact). apply (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E Arb I)).
 apply (PipelineWalkContract.reverse _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)).
 intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
Qed.
End Step.
End PipelineWalkReport.
