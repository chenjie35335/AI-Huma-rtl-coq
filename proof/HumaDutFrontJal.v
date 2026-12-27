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
From Huma Require Import HumaDutNpcDeepJalPdControl HumaDutFrontPacket.
Module FrontJal.
Import MatchFront NpcDeepJalPath.
Definition aligned env (s:nat->IFF) k z :=
 let q:=MatchExtract.cut z 118 6 in let l:=MatchExtract.cut z 115 3 in
 FrontPacket.initialized env s k q /\
 forall h u t p,FrontPacket.path env s k q h u t p -> NpcDeepJalPdVote.direct (cycle s u) l (GprOriginMatch.insn z).
Definition fetch env (s:nat->IFF) j :=
 forall k l t m,(S(S k)<j)%nat -> flag (cycle s k) (RobExecute.issued l)=true ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> aligned env s k (packet s t m).
Theorem decode init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalPdControl.fetch env s j.
Proof.
 intros L B k l t m K I V Y C.
 destruct (B k l t m K I V Y C) as [W D].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as R.
 pose proof (FrontPacket.known _ _ _ _ _ R (bitSlice_bounds 118 124 (packet s t m)) W) as Q.
 destruct (FrontPacket.origin _ _ _ _ _ R Q) as (h&u&a&p&P).
 exists u. split;[destruct P as (_&_&_&_&_&Z&_);exact Z|exact (D h u a p P)].
Qed.
End FrontJal.
