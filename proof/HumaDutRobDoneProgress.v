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
From Huma Require Import HumaDutRobDonePort HumaDutRobDoneCapacity HumaDutRobDonePhysical HumaDutRobDoneSpan
 HumaDutRobDoneStep HumaDutRobDoneCommit HumaDutRobDoneOccupancy HumaDutRobDoneCursor
 HumaDutRobDoneThermo HumaDutRobDone HumaDutRetire.
Module RobProgress.
Import RobCapacity RobOccupancy.
Definition address st offset := (RobCursor.head st + offset) mod 128.
Lemma distinct st x y : 0<=x<y -> y<128 -> address st x <> address st y.
Proof.
  intros X Y E. unfold address in E.
  pose proof (Z.div_mod (RobCursor.head st+x) 128 ltac:(lia)).
  pose proof (Z.div_mod (RobCursor.head st+y) 128 ltac:(lia)). lia.
Qed.
Lemma index st i : Z.of_nat (RobPhysical.index st i) = address st (Z.of_nat i).
Proof.
  unfold RobPhysical.index,RobPort.address,address. rewrite Z2Nat.id;[reflexivity|].
  apply Z.mod_pos_bound;lia.
Qed.
Definition transition st next i :=
  RobPhysical.permission st i /\
  valid st /\ bounded st /\
  (Z.of_nat i < used st) /\
  RobCursor.head next = RobHeadStep.update st /\
  Done.count next =
    (if flag st 89879 then 0 else Done.count st - used st + incoming st) /\
  (forall k, (k<i)%nat -> RobPhysical.index st k <> RobPhysical.index st i) /\
  (forall x, 0<=x<incoming st ->
    address st (Done.count st + x) <> Z.of_nat (RobPhysical.index st i)).
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) st i ->
  transition st next i /\
  (forall k, Priority.event (env j) (env (S j)) st k <-> Z.of_nat k < used st).
Proof.
  intros L st next V.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  assert (C:valid st /\ bounded st).
  { destruct j as [|j].
    - destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
      discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 V)) Z).
    - exact (RobCapacity.on_trace _ _ _ _ T). }
  destruct (Frame.at_edge _ _ _ _ T) as [d H].
  split.
  2: { intro k. unfold Priority.event,used. rewrite (proj2 (RobSpan.spec d st H) k).
       destruct V as [A [B _]]. split; [intros [_ [_ E]];lia|intro;split;[exact A|split;[exact B|lia]]]. }
  pose proof (RobPhysical.event _ _ _ _ _ L V) as P.
  destruct (RobCommit.accounting _ _ _ _ _ L V) as [[I U] [N [_ [X Y]]]].
  fold st next in I,U,N,X,Y.
  unfold transition. split;[exact P|]. split;[exact (proj1 C)|]. split;[exact (proj2 C)|].
  split;[exact I|]. split; [exact X|].
  destruct C as [B A]. unfold valid in B. unfold bounded in A. split.
  - rewrite Y. rewrite (Z.mod_small (Done.count st-used st+incoming st) 256) by lia. reflexivity.
  - split.
    + intros k K E. apply (distinct st (Z.of_nat k) (Z.of_nat i) ltac:(lia) ltac:(lia)).
      now rewrite <- !index,E.
    + intros x J. rewrite index. apply not_eq_sym. apply distinct;lia.
Qed.
End RobProgress.
