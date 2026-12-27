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
From Huma Require Import HumaDutStqDataFinal HumaDutExLoadFields.
From Huma Require Import HumaDutStqDataResolve HumaDutStqDataResolved.
From Huma Require Import HumaDutSqNextReplay HumaDutPriority HumaDutMatchReplay.
Module MemSources.
Definition at_values env snapshots j i (pa size:Z) :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let v := SqNextReplay.selected snapshots j i in
  let x := MatchReplay.dispatched snapshots j i in let op := LoadHistory.key x in
  let q := qid prev i in
  (((fst v =? 5) = LoadHistory.loads op) /\
   (fst v = 5 ->
    pa = LoadAddress.address st /\
    size = LoadHistory.bits op)) /\
  (((fst v =? 6) = stores op /\
   (fst v = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (fst v = 6 ->
    (i = 0%nat -> (snd v =? 1) = false) /\
    SqNextPermit.contract snapshots j i /\
    replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
    HumaStore.width (replayed snapshots j q 6 2 func_in) = bits op /\
    StqDataResolve.agrees env snapshots j q (bits op) (MemStep.operand st i x))).
Definition contract env snapshots j i := at_values env snapshots j i
  (ExLoadFields.read snapshots j i 38 32) (ExLoadFields.read snapshots j i 0 6).
Theorem bridge start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  (contract env snapshots j i <-> StqDataResolved.contract env snapshots j i).
Proof.
  intros L I E.
  destruct (SqNextReplay.event _ _ _ _ i L E) as [K [Y Z]].
  assert (X : NoWrite.insn (fst (snapshots j)) i = MatchReplay.dispatched snapshots j i).
  { destruct j as [|j].
    - destruct E as [_ [R _]]. destruct L as (m & ins & outs & rs & M & D & O1 & R1 & _ & Q & _).
      discriminate (Retire.unique _ _ _ _ _ R Q).
    - exact (MatchReplay.exact_word _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I). }
  destruct (ExLoadFields.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) as [A [W _]].
  unfold contract,at_values. cbv zeta. rewrite <- A,<- W,<- X,<- K,<- Z. reflexivity.
Qed.
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  (contract env snapshots j i <-> MemStep.contract snapshots j i).
Proof.
  intros L I E. rewrite (bridge _ _ _ _ _ L I E). exact (StqDataResolved.equivalent _ _ _ _ _ L I).
Qed.
End MemSources.
