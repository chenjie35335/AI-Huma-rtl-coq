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
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
Module RobOrigin.
Import RobRecover.
Definition invented st n :=
  repair st /\ Done.count st <= offset st /\
  exists x, Done.count st<=x<=offset st /\ RobProgress.address st x = Z.of_nat n.
Lemma move st next x :
  RobCursor.head next = RobHeadStep.moved st ->
  RobProgress.address next x = RobProgress.address st (RobOccupancy.used st + x).
Proof.
  intro A. unfold RobProgress.address,RobHeadStep.moved,RobOccupancy.used in *.
  rewrite A,Z.add_assoc. apply Z.add_mod_idemp_l. lia.
Qed.
Lemma came_from d st next n :
  observed d st -> RobCapacity.valid st -> RobCapacity.bounded st ->
  flag st 89879=false ->
  RobCursor.head next=RobHeadStep.moved st ->
  Done.count next=RobCapacity.next_count st ->
  resident next n ->
  (resident st n /\ WbRobEdge.replaced st n=false) \/
   WbRobEdge.replaced st n=true \/ invented st n.
Proof.
  intros H V B F M C [N [x [X E]]]. rewrite (move _ _ _ M) in E.
  rewrite C in X. unfold RobCapacity.next_count in X. rewrite F in X.
  destruct (Z_lt_ge_dec (RobOccupancy.used st+x) (Done.count st)) as [U|U].
  - assert (Y:0<=RobOccupancy.used st+x<Done.count st).
    { unfold RobCapacity.bounded in B. lia. }
    left. split.
    + split; [exact N|]. exists (RobOccupancy.used st+x). auto.
    + rewrite (RobRetention.replaced st n N). exact (RobAllocation.occupied d st H n _ V B N Y E).
  - right. destruct (flag st 57664) eqn:R.
    + right. rewrite (suspended _ _ H R),Z.add_0_l in E. rewrite (suspended _ _ H R) in U.
      rewrite (kept _ _ H) in X. split;[exact (conj R F)|].
      split; [lia|]. exists x. split;[lia|exact E].
    + left. apply (proj2 (RobRetention.interval d st n H N)).
      exists (RobOccupancy.used st+x-Done.count st). split;[lia|].
      unfold RobEnqueue.target. replace (Done.count st + (RobOccupancy.used st+x-Done.count st))
        with (RobOccupancy.used st+x) by lia. exact E.
Qed.
Theorem back start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  resident next n ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag st 89879=false /\
  ((resident st n /\ WbRobEdge.replaced st n=false) \/
   WbRobEdge.replaced st n=true \/ invented st n).
Proof.
  intros L st next Q.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  destruct (RobCapacity.reset_value _ _ _ _ T) as [b R].
  pose proof (RobOccupancy.on_trace _ _ _ _ b L R) as C.
  fold st next in C.
  destruct b; [|destruct Q as [_ [x [[X Y] _]]];lia].
  split;[exact R|].
  assert (S:RobCapacity.valid st /\ RobCapacity.bounded st).
  { destruct j as [|j].
    - destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
      discriminate (Retire.unique _ _ _ _ _ R Z).
    - exact (RobCapacity.on_trace _ _ _ _ T). }
  destruct S as [V B]. rewrite (proj1 (RobCapacity.step d st H V)) in C.
  assert (F:flag st 89879=false).
  { unfold RobCapacity.next_count in C. destruct (flag st 89879);[|reflexivity].
    destruct Q as [_ [x [[X Y] _]]]. lia. }
  split;[exact F|]. refine (came_from d st next n H V B F _ C Q).
  pose proof (proj1 (RobHeadStep.on_trace _ _ _ _ true L R)) as M.
  change (RobCursor.head next=RobHeadStep.update st) in M. unfold RobHeadStep.update in M.
  now rewrite F in M.
Qed.
End RobOrigin.
