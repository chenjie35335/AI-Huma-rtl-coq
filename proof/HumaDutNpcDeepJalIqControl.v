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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqNop HumaDutNpcDeepJalWriteControl.
From Huma Require Import HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIqInstr HumaDutNpcDeepJalIqCode.
From Huma Require Import HumaDutRankAligned.
From Huma Require Import HumaDutNpcDeepJalIbAgeGuard.
Module NpcDeepJalIqControl.
Import NpcDeepJalPath.
(* Compare dispatch with the physical pre-IDU input at FTQ allocation.
   The valid lane survives no-taken truncation. *)
Definition aligned env (s:nat->IFF) k z :=
 let q:=MatchExtract.cut z 118 6 in let l:=MatchExtract.cut z 115 3 in
 FrontPacket.initialized env s k q /\
 forall h u r p,FrontPacket.path env s k q h u r p ->
 NpcDeepJalIqHeld.valid (cycle s h) l /\
 word (cycle s h) (NpcDeepJalIqInstr.stage l)=GprOriginMatch.insn z.
Definition fetch env (s:nat->IFF) j :=
 forall k l t m,(S(S k)<j)%nat -> flag (cycle s k) (RobExecute.issued l)=true ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> aligned env s k (packet s t m) \/ NpcDeepJalIbAgeGuard.stable env s k t m.
Theorem reduce init env s k z : DutTrace.legal init env s k ->
 GprOriginMatch.insn z mod 128=111 -> aligned env s k z -> NpcDeepJalPdControl.aligned env s k z.
Proof.
 intros L J [W A]. 
 pose proof (FrontPacket.known _ _ _ _ _ L (bitSlice_bounds 118 124 z) W) as Know.
 destruct (FrontPacket.origin _ _ _ _ _ L Know) as (h&u&r&p&B).
 destruct (A h u r p B) as [Valid Code].
 pose proof (NpcDeepJalIqFirst.first _ _ _ _ _ _ _ _ _ _ L (bitSlice_bounds 115 118 z) B Valid) as T.
 pose proof (RankAligned.pc _ _ _ _ _ _ _ _ _ L B) as Pc.
 destruct B as (Br&Bu&_&_&Alloc&F&O&_). exists u. split;[exact F|].
 set (l:=MatchExtract.cut z 115 3) in *.
 assert (Q:0<=l<8) by exact (bitSlice_bounds 115 118 z).
 pose proof (WbRobRetained.prefix _ _ _ _ u L ltac:(lia)) as R.
 pose proof (NpcDeepJalIqCode.origin _ _ _ _ _ l (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) Q Alloc) as C0.
 pose proof (eq_trans (eq_sym C0) Code) as I.
 destruct (linked _ _ _ _ _ _ R O Q) as [C [D E]].
 assert (Y:raw (cycle s r) l=GprOriginMatch.insn z) by exact (eq_trans (eq_sym E) I).
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L ltac:(lia))) as [d [H U]].
 pose proof (NpcDeepJalIqNop.active d (cycle s r) H l Q ltac:(rewrite Y;exact J)) as V.
 destruct (NpcDeepJalIqOffset.direct d (cycle s r) H l Q V ltac:(rewrite Y;exact J)) as [M N].
 rewrite Pc,Y in N. split;[exact (eq_trans C M)|]. split;[exact T|exact (eq_trans D N)].
Qed.
Theorem predecode init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalPdControl.fetch env s j.
Proof.
 intros L B k l t m K I V Y C.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as W.
 apply (reduce _ _ _ k _ W C). destruct (B k l t m K I V Y C) as [A|A];[exact A|].
 exact (NpcDeepJalIbAgeGuard.allocation _ _ _ _ _ _ _ W V Y C A).
Qed.
Theorem written init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalWriteControl.fetch s j.
Proof. intros L F. exact (NpcDeepJalPdControl.written _ _ _ _ L (predecode _ _ _ _ L F)). Qed.
Theorem recover init env s j : DutTrace.legal init env s j ->
 fetch env s j -> NpcDeepJalFront.fetch s j.
Proof. intros L F. exact (NpcDeepJalPdControl.recover _ _ _ _ L (predecode _ _ _ _ L F)). Qed.
End NpcDeepJalIqControl.
