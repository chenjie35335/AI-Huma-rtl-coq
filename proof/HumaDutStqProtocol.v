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
Module StqProtocol.
Definition dec i := nth i [dec0;dec1;dec2;dec3;dec4;dec5;dec6;dec7] dec0.
Lemma checked i : (i < 8)%nat -> cert i (dec i).
Proof.
  destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];intro N;
    [exact dec0_ok|exact dec1_ok|exact dec2_ok|exact dec3_ok|
     exact dec4_ok|exact dec5_ok|exact dec6_ok|exact dec7_ok|lia].
Qed.
Definition permitted st i :=
  let q := qid st i in
  ready st (dec i) && negb (inhibit st q) && (negb (lrsc st q) || sc_pass st q).
Definition committing st i := rob_store st i && negb (flush st).
Lemma decoded start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i < 8)%nat ->
  let st := fst (snapshots j) in active st i = (committing st i && permitted st i).
Proof.
  intros L N st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  unfold active,committing,permitted.
  rewrite (cm_value d st H _ _ N (checked _ N)).
  rewrite !andb_assoc. now rewrite (andb_comm (rob_store st i && ready st (dec i)) (negb (flush st))),
    andb_assoc,(andb_comm (negb (flush st)) (rob_store st i)).
Qed.
Theorem exception_blocked start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i < 8)%nat ->
  let st := fst (snapshots j) in word st 89897 <> 0 ->
  prior st i st_en st_en_in = 0.
Proof.
  intros L N st X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (StqTrace.on_trace _ _ _ _ _ L N) as [_ [E _]].
  unfold st. rewrite E,(decoded _ _ _ _ _ L N). unfold committing,flush,LoadLogic.flag.
  rewrite (NpcRob.exception_flush _ _ H X). now rewrite andb_false_r.
Qed.
Definition raw_key st i := LoadHistory.key (LoadFetch.raw st i).
Definition stores op := (8227 =? op) || ((4131 =? op) || (35 =? op)).
Definition bits op := if 8227 =? op then 32 else if 4131 =? op then 16 else 8.
Definition fires st i := LoadDecode.accepted st && stores (raw_key st i) && negb (LoadDecode.fault st).
Lemma fetch start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in let i := Slots.slot (env j) in
  PhysicalGuard.active st -> StoreDecode.enabled st = fires st i /\ (fires st i = true -> StoreDecode.size st = bits (raw_key st i)).
Proof.
  intros L st i A. pose proof (LoadFetch.fetch _ _ _ _ L A) as F. fold st i in F.
  unfold StoreDecode.enabled,StoreDecode.size,LoadDecode.writing,LoadDecode.store,LoadLogic.hit.
  rewrite LoadHistory.canonical,F. unfold fires. destruct (LoadDecode.accepted st);split;try reflexivity;discriminate.
Qed.
(* The remaining instruction-level obligations mention the fetched word,
   ROB classification, queue readiness and actual write history. No
   observation-flop input or comparison cell is assumed. *)
Definition contract snapshots j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let q := qid prev i in let w := bits (raw_key st i) in
  committing prev i = fires st i /\
  (fires st i = true ->
   permitted prev i = true /\
   replayed snapshots j q 12 32 pa_in = LoadAddress.address st /\
   HumaStore.width (replayed snapshots j q 6 2 func_in) = w /\
   replayed snapshots j q 2 32 data_in mod 2^w = StoreDecodeData.rs2 st mod 2^w).
Theorem bridge start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> contract snapshots j i -> StoreBus.contract prev st i.
Proof.
  intros L st prev i A [C P]. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as N.
  fold i in N. destruct (fetch _ _ _ _ L A) as [F W]. fold st i in F,W.
  apply (StqEffects.bridge _ _ _ _ _ L N). split.
  - change (active prev i = StoreDecode.enabled st).
    transitivity (committing prev i && permitted prev i).
    + exact (decoded _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N).
    + change (committing prev i = fires st i) in C. rewrite C,F.
      destruct (fires st i) eqn:X;[exact (proj1 (P X))|reflexivity].
  - intro E. pose proof (eq_trans (eq_sym F) E) as X.
    change (replayed snapshots j (qid prev i) 12 32 pa_in = LoadAddress.address st /\
      HumaStore.width (replayed snapshots j (qid prev i) 6 2 func_in) = StoreDecode.size st /\
      replayed snapshots j (qid prev i) 2 32 data_in mod 2^StoreDecode.size st =
      StoreDecodeData.rs2 st mod 2^StoreDecode.size st).
    rewrite (W X). exact (proj2 (P X)).
Qed.
End StqProtocol.
Print Assumptions StqProtocol.bridge.
