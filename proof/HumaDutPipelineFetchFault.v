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
From Huma Require Import HumaDutPipelineFetchExact.
Module PipelineFetchFault.
Import PipelineFetchReport PipelineFetchExact.
Definition report old i :=
 WalkNext.iv old i true=true /\ bitSlice (WalkNext.fetch old i) 96 128=upper old i /\
 (PtwRefFault.table (root old i)=true ->
  WalkNext.iv old i false=true /\ bitSlice (WalkNext.fetch old i) 64 96=lower old i) /\
 FetchValid.fault old i=true.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Theorem rejected: PtwLineRecords.enabled old=true -> accepts old i=false ->
 (records old st i <-> report old i).
Proof.
 intros V A. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (PtwLineRecords.capture _ _ _ _ L) as [_ [Sat G]].
 change (word st 232800=word old 235481) in Sat.
 change (WalkGate.enabled_i st=PtwLineRecords.enabled old) in G. rewrite V in G.
 assert (Ok:WalkGate.ok st=false) by exact (eq_trans (PipelineFetchExact.accepted _ _ _ _ L) A).
 pose proof (PtwInputs.selected _ _ _ _ true L) as R. change (word st 104445=root old i) in R.
 pose proof (PtwPhysical.selected _ _ _ _ L) as C. change (word st 104515=child old i) in C.
 pose proof (proj2 (Priority.capture _ _ _ _ L pc pc_in pc_checked pc_ff)) as [_ P].
 change (sfind 104617 st=Sret (HMapBits (Build_SZ (prior old i pc pc_in) 32 false))) in P.
 assert (PC:word st 104617=prior old i pc pc_in) by (unfold word;rewrite P;reflexivity).
 unfold records,report,WalkGate.ask_i0.
 rewrite G,Ok,negb_false_iff,(proj2 (PtwRefRoot.circuit d st H)),R,andb_true_l,!PtwQuery.formula.
 cbn [PtwQuery.index PtwQuery.vp PtwQuery.base PtwInputs.root_word].
 rewrite Sat,PC,R. unfold upper,lower. intuition discriminate.
Qed.
Definition translated_record old i:=if accepts old i then PipelineFetchExact.report old i else report old i.
Theorem enabled:PtwLineRecords.enabled old=true ->
 (records old st i <-> translated_record old i).
Proof.
 intro V. unfold translated_record. destruct (accepts old i) eqn:A.
 - exact (PipelineFetchExact.exact _ _ _ _ L V A).
 - exact (rejected V A).
Qed.
End Report.
End PipelineFetchFault.
