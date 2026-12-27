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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineConsumer
 HumaDutPipelinePulseStore HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutWalkNextMode HumaDutWalkTrace HumaDutCsrIrq HumaDutLdEnable HumaDutTrapNextEpc.
Module PipelineStoreWalk.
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
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.

Lemma necessary : PhysicalChecker.checked st ->
 PipelineStoreChecker.ready env s j /\ WalkMode.records old st i.
Proof.
 intro C. pose proof (PipelineStoreChecker.necessary _ _ _ _ L E N0 F I K C) as D.
 split;[exact D|].
 destruct (PipelineStoreChecker.common _ _ _ _ L E N0 F I K (proj1 D)) as (T&_&_&_&A&_).
 assert (B:CsrIrq.taken old=false) by (apply orb_false_iff in T;tauto).
 apply (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E A B)).
 apply (PipelineWalkContract.reverse _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
 intros n R. exact (TrapNextEpc.port st n ltac:(lia) C).
Qed.
Theorem classify :
 (PhysicalChecker.checked st <-> PipelineStoreChecker.ready env s j /\ WalkMode.records old st i) \/
 PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j.
Proof.
 destruct (PipelinePulseStore.priority _ _ _ _ L E N0 F I K) as [B|B].
 - right. exact (PipelineConsumer.store env s j K B).
 - left. split;[exact necessary|]. intros [[D U] W].
   pose proof (proj1 (proj2 B D)) as Ports.
   exact (proj2 (CsrPathExact.all_ports _ _ _ _ L E
       (PipelineStoreChecker.common _ _ _ _ L E N0 F I K D)
       (fun n R=>Ports n ltac:(lia)) (or_introl W)) U).
Qed.
End Report.
End PipelineStoreWalk.
