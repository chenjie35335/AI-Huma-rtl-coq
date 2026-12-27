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
From Huma Require Import HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaVirtual.
Module StqStaVirtualTrace.
Local Opaque StqUpdate.all.
Lemma priority st q :
  let u:=port_at q in
  (if flag_of st (alloc u) then 0
    else if flag_of st (sta u) then grab st (sta_payload u) 11 32
    else current st q 22) =
  update_value (StqStaHistory.virtual_in st u) (current st q 22).
Proof.
  intro u. unfold StqStaHistory.virtual_in. destruct (flag_of st (alloc u)), (flag_of st (sta u));reflexivity.
Qed.
Theorem actual start env snapshots j q :
  DutTrace.legal start env snapshots j -> 0<=q<64 ->
  ff (fst (snapshots j)) q 22 32 = StqStaHistory.addr env snapshots j q.
Proof.
  intros L Q. destruct (StqStaHistory.history _ _ _ _ _ L Q) as [_ [_ R]]. rewrite <- R.
  clear R. induction j as [|j IH];[reflexivity|].
  rewrite StqHistory.unfold_step,<- (IH (DutEdge.previous _ _ _ _ L)).
  apply (StqHistory.trans _ _ _ _ _ 32);[lia|].
  rewrite (StqStaVirtual.va_next _ _ _ _ _ L Q).
  exact (f_equal (fun z=>z mod 2^32) (priority (fst (snapshots j)) q)).
Qed.
End StqStaVirtualTrace.
