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
From Huma Require Import HumaDutMemOrigin HumaDutStqStaHistory HumaDutStqStaResult HumaDutStqStaWitness.
Module StqStaOrigin.
Definition address_ok env (snapshots:nat->IFF) j q :=
  let st:=fst (snapshots (S j)) in
  (PhysicalGuard.active st /\ LoadDecode.accepted st = true /\ LoadDecode.store st = true /\
   LoadLogic.flag st 99402 = false /\ StqStaWitness.bare_path env snapshots j q st) \/
  StqStaResult.pa env snapshots j q = LoadAddress.address st.
Definition width_ok env snapshots j q x :=
  StqStaWitness.width_path env snapshots j q x \/
  HumaStore.width (StqStaHistory.func env snapshots j q) = bits (LoadHistory.key x).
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
    address_ok env snapshots j q /\
    width_ok env snapshots j q x /\
    (StqDataMatchTag.writer env snapshots j q (bits op) (StqDataVersion.rs2 prev j i x) \/
     StqDataResolve.agrees env snapshots j q (bits op) (MemStep.operand st i x)))).
Lemma payload_origin start env snapshots j q x :
  DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
  stores (LoadHistory.key x) = true ->
  address_ok env snapshots j q -> width_ok env snapshots j q x ->
  replayed snapshots j q 12 32 pa_in = LoadAddress.address (fst (snapshots (S j))) /\
  HumaStore.width (replayed snapshots j q 6 2 func_in) = bits (LoadHistory.key x).
Proof.
  intros L Q D A W. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (StqStaHistory.history _ _ _ _ _ P Q) as [X [Y _]].
  split.
  - refine (eq_trans X _). destruct A as [(R & M & S & B & K)|V].
    + exact (StqStaWitness.physical _ _ _ _ _ L R M S B K).
    + exact (eq_trans (StqStaResult.exact_pa _ _ _ _ _ P) V).
  - refine (eq_trans (f_equal HumaStore.width Y) _). destruct W as [K|V].
    + exact (StqStaWitness.size_ok _ _ _ _ _ D K).
    + exact V.
Qed.
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  (contract env snapshots j i <-> MemOrigin.contract env snapshots j i).
Proof.
  intros L I. pose proof (DutEdge.previous _ _ _ _ L) as P.
  set (q:=qid (fst (snapshots j)) i). set (x:=MatchReplay.dispatched snapshots j i).
  assert (Q:0<=q<64) by exact (proj1 (StqTrace.on_trace _ _ _ _ _ P I)).
  split;intros [U [[A B] C]];refine (conj U (conj (conj A B) _));
    intro V;destruct (C V) as (F & G & X & Y & Z);refine (conj F (conj G _)).
  - assert (D:stores (LoadHistory.key x) = true).
    { unfold x. rewrite <- A,V. reflexivity. }
    destruct (payload_origin _ _ _ _ _ _ L Q D X Y) as [M N]. exact (conj M (conj N Z)).
  - destruct (StqStaHistory.history _ _ _ _ _ P Q) as [M [N _]].
    refine (conj (or_intror _) (conj (or_intror _) Z)).
    + exact (eq_trans (eq_sym (StqStaResult.exact_pa _ _ _ _ _ P)) (eq_trans (eq_sym M) X)).
    + exact (eq_trans (f_equal HumaStore.width (eq_sym N)) Y).
Qed.
Theorem reduce start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  Priority.event (env j) (env (S j)) (fst (snapshots j)) i ->
  contract env snapshots j i -> MemStep.contract snapshots j i.
Proof.
  intros L I E K. exact (MemOrigin.reduce _ _ _ _ _ L I E
    (proj1 (equivalent _ _ _ _ _ L I) K)).
Qed.
End StqStaOrigin.
