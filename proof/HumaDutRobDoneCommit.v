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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneSpan HumaDutRobDoneOccupancy HumaDutRobDone
 HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRetire.
Module RobCommit.
Import RobOccupancy.
Theorem accounting start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) st i ->
  Z.of_nat i < used st <= Done.count st /\
  used st <= 8 /\
  0 <= incoming st < 16 /\
  RobCursor.head next = RobHeadStep.update st /\
  Done.count next =
    if flag st 89879 then 0 else (Done.count st - used st + incoming st) mod 256.
Proof.
  intros L st next V.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (RobDone.event _ _ _ _ _ L V) as P.
  destruct (RobHeadStep.event _ _ _ _ _ L V) as [X [I N]].
  fold st in I,N.
  pose proof (proj1 (Done.count_value d st H)) as W. change (0<=Done.count st<256) in W.
  assert (U:Z.of_nat i < used st <= Done.count st).
  { unfold used. split; [lia|].
    set (k:=(RobSpan.count st - 1)%nat).
    assert (K:EdgeRetire.rob_valid st k = 1).
    { apply (proj2 (proj2 (RobSpan.spec d st H) k)). unfold k. lia. }
    assert (E:Priority.event (env j) (env (S j)) st k) by exact (conj (proj1 V) (conj (proj1 (proj2 V)) K)).
    pose proof (proj1 (proj2 (RobDone.event _ _ _ _ _ L E))) as B.
    change (Z.of_nat k < Done.count st) in B. unfold k in B. lia. }
  split; [exact U|]. split; [unfold used;lia|].
  split; [exact (proj1 (incoming_ok d st H))|]. split; [exact X|].
  unfold next. rewrite (on_trace _ _ _ _ true L (proj1 (proj2 V))).
  change (update st = if flag st 89879 then 0 else (Done.count st - used st + incoming st) mod 256).
  unfold update,keep. rewrite (ordinary d st H (proj1 P)).
  rewrite (Z.mod_small (Done.count st - used st) 256) by lia. reflexivity.
Qed.
Theorem after_reset_or_flush start env snapshots j i :
  DutTrace.legal start env snapshots (S (S j)) ->
  let st := fst (snapshots j) in
  let next := fst (snapshots (S j)) in
  (DutTrace.signal (env j) reset_n_id 1 0 \/
   (DutTrace.signal (env j) reset_n_id 1 1 /\ flag st 89879 = true)) ->
  ~Priority.event (env (S j)) (env (S (S j))) next i.
Proof.
  intros L st next R V.
  pose proof (proj1 (proj2 (RobDone.event _ _ _ _ _ L V))) as I.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  assert (Z:Done.count next = 0).
  { destruct R as [A|[A F]].
    - exact (on_trace _ _ _ _ false T A).
    - unfold next. rewrite (on_trace _ _ _ _ true T A). change (update st = 0). unfold update. now rewrite F. }
  change (Z.of_nat i < Done.count next) in I. lia.
Qed.
End RobCommit.
