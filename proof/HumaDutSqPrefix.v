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
Module SqPrefix.
Lemma snoc wb p ls l :
  prefix_ok wb p (ls ++ [l]) = prefix_ok wb p ls && slot_ok wb (cursor p ls) l.
Proof.
  revert p. induction ls as [|x xs IH];intro p;cbn [prefix_ok cursor app].
  - now rewrite andb_true_r.
  - now rewrite IH,andb_assoc.
Qed.
Lemma group st i : before st (S i) = before st i &&
  (negb (rob_store st i) || (complete st i && aligned st i)).
Proof. unfold before. rewrite extend,snoc. reflexivity. Qed.
Lemma projection st gs :
  forallb (fun bc => flag st (id (fst bc))) gs = all_set st (map fst (gs:list (pin*pin))).
Proof. unfold all_set. induction gs;[reflexivity|cbn;now rewrite IHgs]. Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Lemma prefix_eq i : (i<8)%nat -> all_set st (prefix i) = before st i.
Proof.
  induction i as [|i IH]; intro N;[reflexivity|].
  assert (K : (i<7)%nat) by lia.
  destruct (prefix_certified i K) as [T [A B]].
  destruct (qualify _ _ H i ltac:(lia)) as [X Y].
  pose proof (Stq.neg _ _ H _ _ _ T (decode_rob _ _ H _ _ (checked i ltac:(lia)))) as J.
  pose proof (ReadRoute.bit_value _ _ _ _
    (proj2 (Npc.either_ok _ _ H _ _ _ _ _ _ _ A J Y))) as W.
  pose proof (ReadRoute.bit_value _ _ _ _
    (proj2 (Npc.either_ok _ _ H _ _ _ _ _ _ _ B J X))) as C.
  assert (E : prefix (S i) = prefix i ++ [earlier_wb i;earlier_cmp i]).
  { unfold prefix. rewrite seq_S,flat_map_app. reflexivity. }
  rewrite group,E. unfold all_set. rewrite forallb_app. fold (all_set st (prefix i)).
  rewrite (IH ltac:(lia)). cbn [forallb]. rewrite W,C,andb_true_r.
  destruct (rob_store st i);reflexivity.
Qed.
Lemma ready_eq i : (i<8)%nat ->
  ready st (dec i) = (aligned st i && complete st i && before st i).
Proof.
  intro N. destruct (qualify _ _ H _ N) as [X Y].
  unfold ready. rewrite projection,(proj2 (proj2 (certified _ N))).
  change (flag st (id (cmp i)) && (flag st (id (wb i)) && all_set st (prefix i)) = (aligned st i && complete st i && before st i)).
  rewrite (ReadRoute.bit_value _ _ _ _ X),(ReadRoute.bit_value _ _ _ _ Y),(prefix_eq i N).
  now rewrite andb_assoc.
Qed.
Lemma matching i : (i<8)%nat ->
  cm st (StqTrace.lane i) = cm_match (wbd st) (start st) (earlier st i) (slot st i).
Proof.
  intro N. rewrite (cm_value _ _ H _ _ N (checked _ N)),(ready_eq _ N).
  unfold cm_match,slot_ok. fold (position st i) (before st i).
  change (rob_store st i && (aligned st i && complete st i && before st i) =
    rob_store st i && (negb (rob_store st i) || (complete st i && aligned st i)) && before st i).
  destruct (rob_store st i); [now rewrite (andb_comm (aligned st i))|reflexivity].
Qed.
End Logic.
Theorem actual env0 env snapshots j i :
  DutTrace.legal env0 env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in let q := qid st i in
  prior st i st_en st_en_in =
    Z.b2z (store_valid (wbd st) (start st) (earlier st i) (slot st i)
      (flush st) (inhibit st q) (lrsc st q) (sc_pass st q)).
Proof.
  intros L N st q. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (StqTrace.on_trace _ _ _ _ _ L N) as [_ [E _]].
  unfold st. rewrite E. unfold active. rewrite (matching _ _ H _ N). reflexivity.
Qed.
Theorem enabled env0 env snapshots j i :
  DutTrace.legal env0 env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in let q := qid st i in
  prior st i st_en st_en_in = 1 <->
  rob_store st i = true /\ wbd st q = true /\ q = position st i /\
  before st i = true /\ flush st = false /\ inhibit st q = false /\
  (lrsc st q = false \/ sc_pass st q = true).
Proof.
  intros L N st q. pose proof (actual _ _ _ _ _ L N) as A. fold st q in A. rewrite A.
  etransitivity;[|exact (store_enabled (wbd st) (start st) (earlier st i) (slot st i)
    (flush st) (inhibit st q) (lrsc st q) (sc_pass st q))].
  destruct (store_valid _ _ _ _ _ _ _ _);split;intros;try reflexivity;discriminate.
Qed.
End SqPrefix.
