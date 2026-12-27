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
Module PipelineDataExact.
Definition root old i:=bitSlice (WalkNext.data old i) 65 97.
Definition upper old v:=(bitSlice (word old 235481) 0 20 *1024+bitSlice v 22 32)*4.
Definition lower old i v:=(bitSlice (root old i) 10 30 *1024+bitSlice v 12 22)*4.
Definition report old i v:=
 bitSlice (WalkNext.data old i) 129 130=1 /\
 bitSlice (WalkNext.data old i) 97 129=upper old v /\
 (PtwRefFault.table (root old i)=true ->
   bitSlice (WalkNext.data old i) 64 65=1 /\ bitSlice (WalkNext.data old i) 32 64=lower old i v).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Lemma addresses:
 WalkRef.address st false true=upper old (LoadAddress.va st) /\
 WalkRef.address st false false=lower old i (LoadAddress.va st).
Proof.
 destruct (PtwLineRecords.capture _ _ _ _ L) as [_ [Sat _]].
 change (word st 232800=word old 235481) in Sat.
 pose proof (PtwInputs.selected _ _ _ _ false L) as R.
 change (word st 104268=root old i) in R.
 rewrite !PtwQuery.formula. cbn [PtwQuery.index PtwQuery.vp PtwQuery.base PtwInputs.root_word].
 rewrite Sat,R. split;reflexivity.
Qed.
Lemma child:WalkGate.ask_d0 st=WalkGate.ask_d st && PtwRefFault.table (root old i).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PtwInputs.selected _ _ _ _ false L) as R.
 change (word st 104268=root old i) in R.
 unfold WalkGate.ask_d0,WalkGate.ask_d.
 rewrite (proj2 (PtwDataFlags.level_true d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))),R,andb_assoc.
 reflexivity.
Qed.
Theorem exact:WalkMode.records old st i <->
 (WalkGate.ask_d st=true -> report old i (LoadAddress.va st)) /\ PipelineFetchExact.records old st i.
Proof.
 unfold WalkMode.records,report,PipelineFetchExact.records.
 rewrite child,(proj1 addresses),(proj2 addresses),andb_true_iff. tauto.
Qed.
End Step.
End PipelineDataExact.
