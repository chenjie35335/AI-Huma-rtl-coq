From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutChecker HumaDutPriority HumaDutStqFastTypeQNoA
 HumaDutSlots HumaDutGprOrigin HumaDutGprOriginMatch HumaDutCsrIrq
 HumaDutPipelineTrapCheck HumaDutFenceNextFetch HumaDutPipelineTrapTarget HumaDutFrontRetired HumaDutMatchRobPath
 HumaDutWalkNextMode HumaDutWalkTrace HumaDutPipelineZicsrWalk
 HumaDutPipelineTrapDecoder HumaDutPipelineWidth HumaDutSequential HumaDutCsrRead HumaDutLoadDecode
 HumaDutLoadHistory HumaDutTrapLogic HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutPipelineTrapPassive HumaDutPipelineTrapFence.
Module PipelineTrapWalk.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis S0:CsrIrq.synchronous old=true.
Theorem synchronous :
 (PhysicalChecker.checked st -> WalkTrace.contract st i) ->
 (DutTrace.guarded old (nth 113 assert_ports (0,0)) /\ PhysicalChecker.checked st <->
 (PipelineTrapCheck.control env s j /\ PipelineTrapCheck.fields env s j i) /\ WalkMode.records old st i).
Proof.
 intro Reverse.
 assert (P:StqFastTypeQNoA.rv32im s j) by (intros a b T;apply N;lia).
 split.
 - intros [G Y].
   pose proof (PipelineTrapPassive.necessary _ _ _ _ L E I S0 G Y) as Z.
   pose proof (proj1 (proj2 (PipelineTrapCheck.classified _ _ _ _ L E I S0 (proj1 Z)))) as C.
   exact (conj Z (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E C I) (Reverse Y))).
 - intros [[Z X] W].
   pose proof (proj1 (proj2 (PipelineTrapCheck.classified _ _ _ _ L E I S0 Z))) as C.
   pose proof (DutEdge.previous _ _ _ _ L) as V.
   pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ V P)) as R.
   split.
   + exact (proj1 (proj2 (PipelineTrapTarget.exact _ _ _ _ L E I S0) Z)).
   + apply (PhysicalChecker.assemble _ _ _ _ L). intro Ev.
     split;[exact (proj2 (MatchRobPath.reduction _ _ _ _ L E) (proj1 (FrontRetired.reduce _ _ _ _ i V R)))|].
     split;[exact (proj2 (PipelineZicsrWalk.bridge _ _ _ _ L E C I) W)|].
     exact (conj (PipelineTrapFence.contract _ _ _ _ L E I S0 C)
       (PipelineTrapPassive.core _ _ _ _ L E I S0 (PipelineTrapDecoder.on_event _ _ _ _ _ L E) Z X)).
Qed.
End Trace.
End PipelineTrapWalk.
