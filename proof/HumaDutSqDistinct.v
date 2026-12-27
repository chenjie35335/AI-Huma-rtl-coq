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
Module SqDistinct.
(* The parallel P1 tests are a prefix, even with nonstore holes. *)
Lemma prefix st i j :
  (i<j)%nat -> before st j = true -> rob_store st i = true ->
  complete st i = true /\ qid st i = position st i.
Proof.
  induction j as [|j IH];intro N;[lia|].
  rewrite SqPrefix.group,andb_true_iff. intros [B U] R.
  destruct (Nat.eq_dec i j) as [<-|D];[|exact (IH ltac:(lia) B R)].
  rewrite R in U. cbn [negb orb] in U. unfold aligned in U.
  now rewrite andb_true_iff,Z.eqb_eq in U.
Qed.
Lemma monotone st i j : (i<=j)%nat -> count st i <= count st j.
Proof.
  induction 1;[lia|]. rewrite rank. destruct (rob_store st m);cbn [Z.b2z];lia.
Qed.
Lemma different h c a b : 0 <= a < b -> b < 64 ->
  ptr h (c+a) <> ptr h (c+b).
Proof.
  intros D E X. unfold ptr in X.
  pose proof (Z.div_mod (h+(c+a)) 64 ltac:(lia)) as U.
  pose proof (Z.div_mod (h+(c+b)) 64 ltac:(lia)) as V. lia.
Qed.
(* No arbitrary pointer invariant or assumption on store-data readiness
   is needed to preclude aliasing among commits in one ROB group. *)
Theorem on_trace env0 env snapshots k i j :
  DutTrace.legal env0 env snapshots k -> (i<j<8)%nat ->
  let st := fst (snapshots k) in
  rob_store st i = true -> prior st j st_en st_en_in = 1 ->
  wbd st (qid st i) = true /\ qid st i <> qid st j.
Proof.
  intros L [I J] st R V.
  destruct (proj1 (SqPrefix.enabled _ _ _ _ _ L J) V) as (_ & _ & X & Y & _).
  destruct (prefix st i j I Y R) as [C P]. split;[exact C|].
  fold st in X. rewrite P,X. unfold position,start. rewrite !cursor_n_st.
  fold (count st i) (count st j).
  pose proof (monotone st (S i) j I) as M. rewrite rank,R in M.
  pose proof (bound st j). pose proof (bound st i). cbn [Z.b2z] in M.
  apply different;lia.
Qed.
End SqDistinct.
