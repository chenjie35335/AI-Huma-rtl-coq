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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
Module StqDataFinal.
Definition contract env snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := NoWrite.insn prev i in let op := LoadHistory.key x in
  let q := qid prev i in
  (((LdEnable.kind prev i =? 5) = LoadHistory.loads op) /\
   (LdEnable.kind prev i = 5 ->
    bitSlice (LdTrace.report prev i) 38 70 = LoadAddress.address st /\
    bitSlice (LdTrace.report prev i) 0 6 = LoadHistory.bits op)) /\
  (((Npc.ty prev i =? 6) = stores op /\
   (Npc.ty prev i = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (Npc.ty prev i = 6 ->
    (i = 0%nat -> RobFlags.on prev i 5 = false) /\
    SqNextPermit.contract snapshots j i /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = bits op /\
    StqDataIssue.agrees env snapshots j q (bits op) (MemStep.operand st i x))).
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  (contract env snapshots j i <-> MemStep.contract snapshots j i).
Proof.
  intros L I. pose proof (SqNextPermit.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) as Q.
  rewrite <- (StqDataExecute.equivalent _ _ _ _ _ L I).
  split;intros [Load [Decode Payload]];refine (conj Load (conj Decode _));intro D.
  - destruct (Payload D) as (F & U & V).
    destruct (proj1 Q U) as [O [S C]]. exact (conj F (conj O (conj S (conj C V)))).
  - destruct (Payload D) as (F & O & S & C & V).
    exact (conj F (conj (proj2 Q (conj O (conj S C))) V)).
Qed.
Theorem permit_issue start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  (contract env snapshots j i <-> SqNextMem.contract snapshots j i).
Proof.
  intros L I. rewrite (equivalent _ _ _ _ _ L I), (SqNextMem.equivalent _ _ _ _ _ L I).
  reflexivity.
Qed.
End StqDataFinal.
