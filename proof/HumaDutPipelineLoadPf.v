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

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineLoadPfRetire HumaDutPipelineLoadPfIssue HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutLdEnable.
Module PipelineLoadPf.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Theorem by_opcode k b:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap old=false -> x mod 128=3 ->
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 NpcDeepLdIqLsuFault.failed (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=false.
Proof.
 intros L E N Tr Code Fin.
 destruct (PipelineLoadPfRetire.by_opcode _ _ _ _ L E N Tr Code _ _ Fin) as [W P].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 exact (PipelineLoadPfIssue.excluded _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia))
   (proj1 (RobPort.coordinates _ _ V B)) W P).
Qed.
Theorem clean k b:
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s j ->
 word old 89879=0 -> IrqWinner.admits old ->
 LoadHistory.loads (LoadHistory.key x)=true ->
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 NpcDeepLdIqLsuFault.failed (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=false.
Proof.
 intros L E N F I K. exact (by_opcode k b L E N (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I))
   (StqFastTypeStore.load_opcode _ K)).
Qed.
End Report.
End PipelineLoadPf.
