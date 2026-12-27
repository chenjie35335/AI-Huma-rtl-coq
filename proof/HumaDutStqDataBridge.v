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
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqHistory HumaDutStqProtocol HumaDutStqDataHistory
 HumaDutStoreDecodeData HumaDutLoadAddress HumaDutStoreBus.
Import StqHistory StqProtocol StqDataHistory.
Module StqDataBridge.
Definition contract (snapshots:nat -> IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let q := qid prev i in let w := bits (raw_key st i) in
  committing prev i = fires st i /\
  (fires st i = true ->
   permitted prev i = true /\
   replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
   HumaStore.width (replayed snapshots j q 6 2 func_in) = w /\
   source_agrees snapshots j q w (StoreDecodeData.rs2 st)).
Lemma width_bounds op : 0 <= bits op <= 32.
Proof. unfold bits. destruct (8227 =? op),(4131 =? op);lia. Qed.
Theorem protocol start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  (contract snapshots j i <-> StqProtocol.contract snapshots j i).
Proof.
  intros L I. pose proof (DutEdge.previous _ _ _ _ L) as T.
  pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ T I)) as Q.
  pose proof (agreement _ _ _ _ _ _ (StoreDecodeData.rs2 (fst (snapshots (S j))))
    T Q (width_bounds (raw_key (fst (snapshots (S j))) i))) as A.
  split;intros [E P];split;try exact E;intro F;destruct (P F) as [W [V [S D]]];
    refine (conj W (conj V (conj S _)));[exact (proj2 A D)|exact (proj1 A D)].
Qed.
Theorem bridge start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> contract snapshots j i -> StoreBus.contract prev st i.
Proof.
  intros L st prev i A C.
  exact (StqProtocol.bridge _ _ _ _ L A (proj1 (protocol _ _ _ _ i L
    (proj1 (Slots.on_trace _ _ _ _ L))) C)).
Qed.
End StqDataBridge.
