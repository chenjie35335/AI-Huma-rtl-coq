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
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRecovery HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutRobDoneDispatch HumaDutRobDoneOccupancy HumaDutRobDoneCapacity HumaDutRobDoneThermo
 HumaDutWbRobEdge HumaDutWbRobRetained HumaDutRetire.
Module RobHistory.
Import RobRecover RobOrigin.
Definition continuous env (snapshots : nat -> IFF) a j n :=
  (a<j)%nat /\
  (forall m, (a<=m<j)%nat ->
    DutTrace.signal (env m) reset_n_id 1 1 /\ flag (fst (snapshots m)) 89879=false /\
    resident (fst (snapshots (S m))) n) /\
  WbRobRetained.unallocated snapshots (S a) j n.
Definition allocated st n :=
  WbRobEdge.replaced st n=true /\
  exists i, RobEnqueue.active st i /\ RobDispatch.index st i = Z.of_nat n.
Definition sourced env snapshots j n :=
  exists a, continuous env snapshots a j n /\ allocated (fst (snapshots a)) n.
Definition expanded env snapshots j n :=
  exists a, continuous env snapshots a j n /\ invented (fst (snapshots a)) n.
Definition redirects env (snapshots:nat->IFF) j :=
  forall a, (a<j)%nat -> DutTrace.signal (env a) reset_n_id 1 1 ->
    repair (fst (snapshots a)) -> RobRecover.in_window (fst (snapshots a)).
Lemma extend env snapshots a j n :
  continuous env snapshots a j n ->
  DutTrace.signal (env j) reset_n_id 1 1 ->
  flag (fst (snapshots j)) 89879=false ->
  resident (fst (snapshots (S j))) n -> WbRobEdge.replaced (fst (snapshots j)) n=false ->
  continuous env snapshots a (S j) n.
Proof.
  intros [A [C U]] R F Q Z. split;[lia|]. split.
  - intros m M. destruct (Nat.eq_dec m j) as [->|N];[auto|apply C;lia].
  - intros m M. destruct (Nat.eq_dec m j) as [->|N];[exact Z|apply U;lia].
Qed.
Theorem history start env snapshots j n :
  DutTrace.legal start env snapshots j -> (0<j)%nat ->
  resident (fst (snapshots j)) n ->
  sourced env snapshots j n \/ expanded env snapshots j n.
Proof.
  induction j as [|j IH];[lia|]. intros L J Q.
  destruct (back _ _ _ _ _ L Q) as [R [F [[P U]|[A|E]]]].
  - pose proof (DutEdge.previous _ _ _ _ L) as T.
    assert (K:(0<j)%nat).
    { destruct j; [|lia].
      destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
      discriminate (Retire.unique _ _ _ _ _ R Z). }
    destruct (IH T K P) as [[a [C X]]|[a [C X]]].
    + left. exists a. exact (conj (extend _ _ _ _ _ C R F Q U) X).
    + right. exists a. exact (conj (extend _ _ _ _ _ C R F Q U) X).
  - left. exists j. split.
    + split;[lia|]. split;[intros m M;replace m with j by lia;auto|intros m M;lia].
    + split; [exact A|].
      destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
      apply (proj1 (RobAllocation.exact_lane d _ H _ (proj1 Q))).
      now rewrite <- (RobRetention.replaced _ _ (proj1 Q)).
  - right. exists j. split;[|exact E].
    split;[lia|]. split;[intros m M;replace m with j by lia;auto|intros m M;lia].
Qed.
Theorem valid_redirect env snapshots j n :
  redirects env snapshots j -> ~ expanded env snapshots j n.
Proof.
  intros D [a [[A [C _]] [P [I _]]]].
  pose proof (D a A (proj1 (C a ltac:(lia))) P) as E.
  unfold RobRecover.in_window in E. lia.
Qed.
Theorem resident_source start env snapshots j n :
  DutTrace.legal start env snapshots j -> (0<j)%nat -> redirects env snapshots j ->
  resident (fst (snapshots j)) n -> sourced env snapshots j n.
Proof.
  intros L J D Q. destruct (history _ _ _ _ _ L J Q);[assumption|].
  exfalso. exact (valid_redirect _ _ _ _ D H).
Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
  forall k, (k<=i)%nat -> let n := RobPhysical.index st k in
  sourced env snapshots j n \/ expanded env snapshots j n.
Proof.
  intros L st V k K n.
  pose proof (DutEdge.previous _ _ _ _ L) as T.
  assert (J:(0<j)%nat).
  { destruct j; [|lia].
    destruct T as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
    discriminate (Retire.unique _ _ _ _ _ (proj1 (proj2 V)) Z). }
  apply (history _ _ _ _ _ T J).
  destruct (proj1 (RobProgress.event _ _ _ _ _ L V)) as [P [_ [B [I _]]]].
  fold st in P,B,I. split; [exact (proj1 (proj2 (proj2 (proj2 P)) k K))|].
  exists (Z.of_nat k). fold st. split; [unfold RobCapacity.bounded in B;lia|].
  symmetry. exact (RobProgress.index st k).
Qed.
Theorem event_source start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in Priority.event (env j) (env (S j)) st i ->
  redirects env snapshots j ->
  forall k, (k<=i)%nat -> sourced env snapshots j (RobPhysical.index st k).
Proof.
  intros L st V D k K. destruct (event _ _ _ _ _ L V k K) as [A|E].
  - exact A.
  - exfalso. exact (valid_redirect _ _ _ _ D E).
Qed.
End RobHistory.
