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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutReadLanes HumaDutLoadCore.
From Huma Require Import HumaDutStqDataArch.
Module StqDataBefore.
Import Bus ReadZero PrfPort StqDataArch.
Theorem capture start env snapshots j r :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> 0<r<32 ->
  let prev:=fst (snapshots j) in
  0<=tag_at prev r<128 /\
  ReadLanes.bank_read (fst (snapshots (S j))) O r =
    PrfBank.architectural prev (tag_at prev r).
Proof.
  intros L [_ X] A prev. rewrite row by assumption.
  destruct (checked _ A) as (P & C & M & W).
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [B G]]].
  destruct (Frame.at_edge _ _ _ _ L) as [f F].
  assert (R:routed d prev).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (G _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (B _ _ _ E) V). }
  assert (Reset : rd d prev 2 = value 1 (Z.b2z true))
    by exact (eq_trans (B _ _ _ Retire.reset_row) X).
  destruct (word_at _ _ _ _ H P) as [Q T]. split;[exact Q|].
  pose proof (access _ _ H _ _ C R Q T) as V.
  destruct C as (_ & _ & _ & _ & _ & _ & D & _).
  destruct (word_at _ _ _ _ H (width_of _ _ _ D)) as [Y Z].
  pose proof (masked_value _ _ H _ 32 _ _ _ M ltac:(lia) Y Reset Z) as K.
  pose proof (transfer _ _ _ _ _ H F J U _ _ _ _ W (width_of _ _ _ M) ltac:(lia) K) as T'.
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ F _ _ _ W))) in T'.
  cbn [RV.lhs HumaDutEdgeRetire.EdgeRetire.register] in T'. unfold word at 1. rewrite T'. exact V.
Qed.
End StqDataBefore.
