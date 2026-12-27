From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge HumaDutNpcDeepJalFifoMux
 HumaDutMatchDecodeBus HumaDutWbRobRetained HumaDutNpcDeepJalWriteControl HumaDutNpcNextDirect HumaDutMatchFtqOrigin.

From Huma Require Import HumaDutNpcDeepJalFifoLane HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBase
 HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract.

From Huma Require Import HumaDutNpcDeepJalFifoControl HumaDutNpcNextCond HumaDutNpcDeepIqBranch
 HumaDutCsrIrq HumaDutReadRoute HumaDutExMulMask HumaDutArbGate HumaDutStqUpdate HumaDutNpcDeepBackActive.

From Huma Require Import HumaDutNpcDeepJalPdKind HumaDutStqFastTypeQBBlocked HumaDutStateNextOnehot
 HumaDutNpcDeepBackLeast HumaDutPtwNextOneHot HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepJalPdVector HumaDutNpcDeepJalPdFirst HumaDutArb.

From Huma Require Import HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdVote.
Module NpcDeepJalPdControl.
Import MatchFront NpcDeepJalPath.
Definition aligned env (s:nat->IFF) k z :=
 let q:=MatchExtract.cut z 118 6 in let l:=MatchExtract.cut z 115 3 in
 exists u, MatchSource.trace env s k q=Sent u /\ NpcDeepJalPdVote.direct (cycle s u) l (GprOriginMatch.insn z).
Definition fetch env (s:nat->IFF) j :=
 forall k l t m,(S(S k)<j)%nat -> flag (cycle s k) (RobExecute.issued l)=true ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> aligned env s k (packet s t m).
Theorem fifo init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalFifoControl.fetch env s j.
Proof.
 intros L B k l t m K I V Y C.
 destruct (B k l t m K I V Y C) as (u&T&A). exists u. split;[exact T|].
 pose proof (MatchSource.earlier _ _ _ _ _ T) as E.
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ u L ltac:(lia))) as [d [H U]].
 exact (NpcDeepJalPdVote.corrected d _ (MatchExtract.cut (packet s t m) 115 3) _ H U (bitSlice_bounds 115 118 (packet s t m)) A).
Qed.
Theorem written init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalWriteControl.fetch s j.
Proof. intros L F. exact (NpcDeepJalFifoControl.written _ _ _ _ L (fifo _ _ _ _ L F)). Qed.
Theorem recover init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalFront.fetch s j.
Proof. intros L F. exact (NpcDeepJalFifoControl.recover _ _ _ _ L (fifo _ _ _ _ L F)). Qed.
End NpcDeepJalPdControl.
