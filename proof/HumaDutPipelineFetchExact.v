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
Module PipelineFetchExact.
Import PipelineFetchReport.
Definition upper old i :=
 (bitSlice (word old 235481) 0 20*1024+bitSlice (prior old i pc pc_in) 22 32)*4.
Definition lower old i :=
 (bitSlice (root old i) 10 30*1024+bitSlice (prior old i pc pc_in) 12 22)*4.
Definition translated old i :=
 let v:=prior old i pc pc_in in
 if HumaWalkChecker.dut_descend (root old i)
 then parts (bitSlice (child old i) 10 30) (bitSlice v 0 12) 20 12
 else parts (bitSlice (root old i) 20 30) (bitSlice v 0 22) 10 22.
Definition report old i :=
 WalkNext.iv old i true=true /\ bitSlice (WalkNext.fetch old i) 96 128=upper old i /\
 (PtwRefFault.table (root old i)=true ->
  WalkNext.iv old i false=true /\ bitSlice (WalkNext.fetch old i) 64 96=lower old i) /\
 FetchValid.fault old i=false /\ WalkPa.physical old i=translated old i.
Definition records old st i :=
 (WalkGate.enabled_i st=true -> WalkNext.iv old i true=true /\
  bitSlice (WalkNext.fetch old i) 96 128=WalkRef.address st true true) /\
 (WalkGate.ask_i0 st=true -> WalkNext.iv old i false=true /\
  bitSlice (WalkNext.fetch old i) 64 96=WalkRef.address st true false) /\
 negb (FetchValid.fault old i)=WalkGate.ok st /\
 (WalkGate.ok st=true -> WalkPa.physical old i=WalkRef.fetch_pa st).
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Lemma accepted:WalkGate.ok st=accepts old i.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold old,i,st. rewrite <-(PipelineFetchReport.selected _ _ _ _ L).
 unfold NpcFetch.fetched,NpcFetch.vm,NpcFetch.valid_page,WalkGate.ok.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (WalkGate.satp_bits d _ H))). reflexivity.
Qed.
Theorem exact: PtwLineRecords.enabled old=true -> accepts old i=true ->
 (records old st i <-> report old i).
Proof.
 intros V A. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (PtwLineRecords.capture _ _ _ _ L) as [_ [Sat G]].
 change (word st 232800=word old 235481) in Sat.
 change (WalkGate.enabled_i st=PtwLineRecords.enabled old) in G. rewrite V in G.
 assert (Ok:WalkGate.ok st=true) by exact (eq_trans accepted A).
 pose proof (PtwInputs.selected _ _ _ _ true L) as R. change (word st 104445=root old i) in R.
 pose proof (PtwPhysical.selected _ _ _ _ L) as C. change (word st 104515=child old i) in C.
 pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [_ P].
 change (sfind 104617 st=Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in P.
 assert (PC:word st 104617=prior old i pc pc_in) by (unfold word;rewrite P;reflexivity).
 assert (PA:WalkRef.fetch_pa st=translated old i).
 { unfold WalkRef.fetch_pa. rewrite G,(PtwPhysical.translated d st H G Ok).
   change ((if HumaWalkChecker.dut_descend (word st 104445)
      then parts (bitSlice (word st 104515) 10 30) (bitSlice (word st 104617) 0 12) 20 12
      else parts (bitSlice (word st 104445) 20 30) (bitSlice (word st 104617) 0 22) 10 22)=translated old i).
   rewrite PC,R,C. reflexivity. }
 unfold records,report,WalkGate.ask_i0.
 rewrite G,Ok,PA,negb_true_iff,(proj2 (PtwRefRoot.circuit d st H)),R,andb_true_l,!PtwQuery.formula.
 cbn [PtwQuery.index PtwQuery.vp PtwQuery.base PtwInputs.root_word].
 rewrite Sat,PC,R. unfold upper,lower. tauto.
Qed.
End Report.
End PipelineFetchExact.
