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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyStore HumaDutMemReadyQueue HumaDutMemReadyLoad.
Module MemReadyAll.
Definition slot st i :=
  (rst st=true -> StqProtocol.committing st i=true -> StqProtocol.permitted st i=true ->
   MemReadyQueue.ready st i) /\
  (rst st=true -> LdEnable.valid st i=true -> MemReadyLoad.ready st i).
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st:=fst (snapshots j) in
  (forall u, (u<16)%nat -> DutTrace.guarded st (MemReady.port u)) <->
  (forall i, (i<8)%nat -> slot st i).
Proof.
  intros L st. split.
  - intros D i I. split.
    + apply (proj1 (MemReadyQueue.on_trace _ _ _ _ _ L I)).
      apply D. unfold MemReadyStore.pos. lia.
    + apply (proj1 (MemReadyLoad.on_trace _ _ _ _ _ L I)).
      apply D. unfold MemReadyLoad.pos. lia.
  - intros V u U. set (i:=(u/2)%nat).
    pose proof (Nat.div_mod u 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as B. fold i in D.
    assert (I:(i<8)%nat) by lia.
    destruct (V i I) as [S A].
    assert (u=MemReadyStore.pos i \/ u=MemReadyLoad.pos i) as [E|E]
      by (unfold MemReadyStore.pos,MemReadyLoad.pos;lia).
    + rewrite E. exact (proj2 (MemReadyQueue.on_trace _ _ _ _ _ L I) S).
    + rewrite E. exact (proj2 (MemReadyLoad.on_trace _ _ _ _ _ L I) A).
Qed.
End MemReadyAll.
