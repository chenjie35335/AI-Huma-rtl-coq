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
From Huma Require Import HumaDutMemSources HumaDutExLoadTimeline HumaDutExLoadResolve
 HumaDutSqNextGeneration HumaDutStqDataVersion HumaDutStqDataMatchTag.
From Huma Require Import HumaDutStqStaHistory HumaDutStqStaResult.
Module MemIssue.
Definition contract env snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let v := SqNextReplay.selected snapshots j i in
  let x := MatchReplay.dispatched snapshots j i in let op := LoadHistory.key x in
  let q := qid prev i in
  (((fst v =? 5) = LoadHistory.loads op) /\
   (fst v = 5 ->
    ExLoadResolve.at_write snapshots j i (LoadAddress.address st) (LoadHistory.bits op))) /\
  (((fst v =? 6) = stores op /\
   (fst v = 18 -> pick prev 5 (Npc.rob i 68) = 2)) /\
  (fst v = 6 ->
    (i = 0%nat -> SqNextGeneration.protected snapshots j i) /\
    SqNextPermit.contract snapshots j i /\
    StqStaResult.pa env snapshots j q = LoadAddress.address st /\
    HumaStore.width (StqStaHistory.func env snapshots j q) = bits op /\
    (StqDataMatchTag.writer env snapshots j q (bits op) (StqDataVersion.rs2 prev j i x) \/
     StqDataResolve.agrees env snapshots j q (bits op) (MemStep.operand st i x)))).
Theorem reduce start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  contract env snapshots j i -> MemStep.contract snapshots j i.
Proof.
  intros L I E. pose proof (DutEdge.previous _ _ _ _ L) as P.
  assert (J:(0<j)%nat).
  { destruct j;[|lia]. destruct P as (m & ins & outs & rows & M & Inp & O & R & _ & X & _).
    discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 E)) X). }
  intros [[A W0] [B C]]. apply (proj1 (MemSources.equivalent _ _ _ _ _ L I E)).
  split.
  { split;[exact A|]. intro T. refine (proj2 (ExLoadResolve.equivalent _ _ _ _ _ _ _ P J I _) (W0 T)).
    rewrite <- A,T. reflexivity. }
  split;[exact B|]. intro S0.
  destruct (C S0) as (F & G & X & Y & Z0).
  split.
  - intro H. rewrite <- (proj2 (proj2 (SqNextReplay.event _ _ _ _ i L E))).
    exact (proj2 (SqNextGeneration.event _ _ _ _ i L E) (F H)).
  - pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ P I)) as Q.
    destruct (StqStaHistory.history _ _ _ _ _ P Q) as [PA [Func _]].
    rewrite (StqStaResult.exact_pa _ _ _ _ _ P) in PA.
    refine (conj G (conj (eq_trans PA X) (conj (eq_trans (f_equal HumaStore.width Func) Y) _))). destruct Z0 as [W|D];[|exact D].
    refine (StqDataMatchTag.store _ _ _ _ _ _ _ _ L (proj1 (proj2 E)) I _ W).
    unfold StqProtocol.bits. repeat destruct (_ =? _);lia.
Qed.
End MemIssue.
