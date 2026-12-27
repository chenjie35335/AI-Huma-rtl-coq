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
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineSyncFetch HumaDutPipelineTrapStepRecords
 HumaDutStqProtocol HumaDutCsrIrq HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load.
From Huma Require Import HumaDutWbRobGeneration HumaDutPipelineSyncClass HumaDutPipelineSyncDrive
 HumaDutPipelineTrapStepPulse HumaDutPipelineSyncSideRob HumaDutRobDonePhysical HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutPipelineSyncDirection HumaDutPipelineSyncSelected HumaDutPipelineTrapDiagPorts HumaDutPipelineTrapDiag HumaDutStqFastTypeQPulse HumaDutStq HumaDutLoadCore.
Module PipelineSyncLast.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let n:=RobPhysical.index old i.
Let tag:=word old 89888.
Theorem split t m:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s j ->
 CsrIrq.synchronous old=true -> PipelineTrapStepRecords.page s j ->
 WbRobGeneration.origin env s j n t m ->
 exists k b,(S t<k<j)%nat /\
 ((tag=32 /\ (6<=b<10)%nat /\ PipelineSyncDrive.active (fst(s k)) n b) \/
  (tag=16 /\ (10<=b<13)%nat /\ LoadLogic.flag (fst(s k)) (Stq.id (fst (StqFastTypeQPulse.gate (b-10) n)))=true)) /\
 PipelineTrapDiag.written env s j=Some (PipelineSyncDrive.value_at (fst(s k)) b) /\
 (forall r,(k<r<j)%nat -> PipelineTrapDiagPorts.drive (fst(s r)) n=None).
Proof.
 intros L E N Y Pg O.
 destruct (PipelineSyncSelected.last _ _ _ _ L E N Y Pg) as (a&l&k&b&G&K&I&F&W&S0).
 destruct (WbRobGeneration.unique _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) G O) as [-> ->].
 pose proof (PipelineSyncDirection.port _ _ _ _ _ _ _ _ _ L E N Y Pg eq_refl O K I F) as D.
 exists k,b. split;[exact K|]. split;[|exact (conj W S0)].
 unfold PipelineSyncDrive.fires in F. destruct (Nat.ltb_spec b 10) as [B|B].
 - left. exact (conj (proj1 D B) (conj (conj (proj1 I) B) F)).
 - right. split;[destruct Pg as [Z|Z];[exact Z|exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ B (proj2 D Z))))]|].
   exact (conj (conj B (proj2 I)) F).
Qed.
End Trace.
End PipelineSyncLast.
