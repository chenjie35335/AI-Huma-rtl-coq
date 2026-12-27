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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutLoadFetch
  HumaDutRead HumaDutReadTrace HumaDutReadZero HumaDutStoreDecode
  HumaDutStoreDecodeData HumaDutRs2Rows HumaDutRs2Decode.
Module Rs2.
Import Bus LoadDecode.
Theorem writing_source start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st -> ReadTrace.matching st i -> writing st = true ->
  word st 215215 = source st i rs2_data.
Proof.
  intros Legal st i A M W.
  destruct (Slots.on_trace _ _ _ _ Legal) as [I F].
  destruct (Frame.at_edge _ _ _ _ Legal) as [d H].
  destruct (Rs2Decode.selects d st H A W) as [Uses Ref].
  pose proof (LoadFetch.fetch _ _ _ _ Legal A) as Fetch.
  apply andb_true_iff in W as [Accepted _].
  fold st i in Fetch. rewrite Accepted, <- (M A Accepted) in Fetch.
  rewrite Fetch in Ref.
  destruct (DutRead.read_pair _ _ _ _ Legal) as (_ & Addr & _ & Data).
  fold st i in Addr,Data.
  pose proof (F _ rs2_data_checked) as X.
  change (DutTrace.signal st 104732 32 (source st i rs2_data)) in X.
  refine (Rs2Rows.read _ _ _ _ H Addr Ref Uses X _). intro Zero.
  rewrite Zero in Data. rewrite (Retire.unique _ _ _ _ _ X Data).
  destruct k as [|j].
  - pose proof (proj1 (proj1 (Retire.enable_iff _ _ _ _ Legal) A)) as Reset.
    destruct Legal as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
    discriminate (Retire.unique _ _ _ _ _ Reset R).
  - exact (ReadZero.zero_after _ _ _ _ Legal _ I).
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  PhysicalGuard.active st -> ReadTrace.matching st i -> StoreDecode.enabled st = true ->
  StoreDecodeData.rs2 st = source st i rs2_data.
Proof.
  intros Legal st i A M E. apply (writing_source _ _ _ _ Legal A M).
  exact (proj1 (proj1 (andb_true_iff _ _) E)).
Qed.
End Rs2.
Print Assumptions Rs2.on_trace.
