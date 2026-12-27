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
Import StqUpdate StqWrite StqTrace StqHistory.
Module StqEffects.
Definition payload snapshots j i :=
  let q := qid (fst (snapshots j)) i in let st := fst (snapshots (S j)) in
  let w := StoreDecode.size st in
  replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
  HumaStore.width (replayed snapshots j q 6 2 func_in) = w /\
  replayed snapshots j q 2 32 data_in mod 2^w = StoreDecodeData.rs2 st mod 2^w.
Definition contract snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  active prev i = StoreDecode.enabled st /\
  (StoreDecode.enabled st = true -> payload snapshots j i).
Theorem bridge start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i < 8)%nat ->
  contract snapshots j i -> StoreBus.contract (fst (snapshots j)) (fst (snapshots (S j))) i.
Proof.
  intros L N [E P]. split;[exact E|]. intro A.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ T N)) as Q.
  destruct (StqHistory.on_trace _ _ _ _ _ T Q) as [D [X W]].
  now rewrite D,X,W;apply P.
Qed.
End StqEffects.
