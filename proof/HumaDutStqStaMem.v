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
From Huma Require Import HumaDutMemSources HumaDutExLoadTimeline.
From Huma Require Import HumaDutMemTimeline HumaDutStqStaHistory.
Module StqStaMem.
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
    StqStaHistory.pa env snapshots j q = LoadAddress.address st /\
    HumaStore.width (StqStaHistory.func env snapshots j q) = bits op /\
    StqDataResolve.agrees env snapshots j q (bits op) (MemStep.operand st i x))).
Lemma at_values_equivalent start env snapshots j i pa size :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  (at_values env snapshots j i pa size <-> MemSources.at_values env snapshots j i pa size).
Proof.
  intros L I. pose proof (DutEdge.previous _ _ _ _ L) as T.
  pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ T I)) as Q.
  destruct (StqStaHistory.history _ _ _ _ _ T Q) as [A [B _]].
  unfold at_values,MemSources.at_values. cbv zeta.
  split;intros [U [V K]];refine (conj U (conj V _));intro E;destruct (K E) as [G [P [X [Y Z]]]];
    refine (conj G (conj P (conj _ (conj _ Z)))).
  - exact (eq_trans A X).
  - exact (eq_trans (f_equal HumaStore.width B) Y).
  - exact (eq_trans (eq_sym A) X).
  - exact (eq_trans (f_equal HumaStore.width (eq_sym B)) Y).
Qed.
Definition contract env snapshots j i := at_values env snapshots j i
  (ExLoadTimeline.read snapshots j i 38 32) (ExLoadTimeline.read snapshots j i 0 6).
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  (contract env snapshots j i <-> MemStep.contract snapshots j i).
Proof.
  intros L I E. unfold contract. rewrite (at_values_equivalent _ _ _ _ _ _ _ L I).
  exact (MemTimeline.equivalent _ _ _ _ _ L I E).
Qed.
End StqStaMem.
