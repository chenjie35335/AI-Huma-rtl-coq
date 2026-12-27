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
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneOccupancy HumaDutRobDoneCapacity
 HumaDutRobDoneStall HumaDutRobDoneOrder HumaDutRobDoneOffers HumaDutRobDoneDispatch
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutRobDoneCursor.
Module RobEnqueue.
Import RobTally RobStall.
Definition rank st i := tally (take st) i.
Definition active st i := (i<8)%nat /\ take st i = true.
Definition target st r := RobProgress.address st (Done.count st+r).
Lemma ordered f i j : (i<j)%nat -> f i=true -> tally f i<tally f j.
Proof.
  intros I X. induction j as [|j IH];[lia|].
  cbn [tally]. destruct (Nat.eq_dec i j) as [->|N].
  - rewrite X. cbn [Z.b2z]. lia.
  - specialize (IH ltac:(lia)). destruct (f j);cbn [Z.b2z];lia.
Qed.
Lemma onto f n r : 0<=r<tally f n ->
  exists i,(i<n)%nat /\ f i=true /\ tally f i=r.
Proof.
  induction n as [|n IH];cbn [tally];intro R;[lia|].
  destruct (Z_lt_ge_dec r (tally f n)).
  - destruct (IH ltac:(lia)) as [i [I A]]. exists i. auto.
  - exists n. destruct (f n);cbn [Z.b2z] in *;split;[lia|split;[reflexivity|lia]|lia|lia].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma prefix i : active st i -> forall k,(k<i)%nat -> take st k=offer st k.
Proof.
  intros [I A] k K. destruct (offer st k) eqn:T.
  - apply andb_true_iff in A as [X Y].
    destruct (proj1 (RobOrder.permitted _ _ H i I) X) as [_ C].
    unfold take. apply andb_true_iff. split; [|exact Y].
    apply (proj2 (RobOrder.permitted _ _ H k ltac:(lia))).
    split; [exact (admitted _ _ H k ltac:(lia) (C _ K) T)|].
    intros j J. apply C;lia.
  - destruct (take st k) eqn:F; [|reflexivity].
    pose proof (proj1 (proj1 (RobOffers.eligible d st H k ltac:(lia) F))). congruence.
Qed.
Lemma rank_value i : active st i -> rank st i = tally (offer st) i.
Proof.
  intro A. pose proof (prefix _ A) as P. unfold rank. clear A.
  induction i;[reflexivity|]. cbn [tally]. rewrite (P i ltac:(lia)), IHi;
    [reflexivity|intros;apply P;lia].
Qed.
Lemma position i : active st i ->
  0<=rank st i<RobOccupancy.incoming st /\ RobDispatch.index st i = target st (rank st i).
Proof.
  intros A. rewrite (RobTally.incoming _ _ H). split.
  - exact (conj (proj1 (range _ _)) (ordered _ _ _ (proj1 A) (proj2 A))).
  - rewrite (rank_value _ A). exact (RobDispatch.actual _ _ H i (proj1 A)).
Qed.
Theorem image x :
  (exists i, active st i /\ RobDispatch.index st i = x) <->
  (exists r, 0<=r<RobOccupancy.incoming st /\ target st r = x).
Proof.
  split.
  - intros [i [A <-]]. destruct (position _ A) as [R X].
    exists (rank st i). auto.
  - intros [r [R <-]]. rewrite (RobTally.incoming _ _ H) in R.
    destruct (onto _ _ _ R) as [i [I [X Y]]].
    exists i. assert (A:active st i) by exact (conj I X). split;[exact A|].
    rewrite (proj2 (position _ A)). now unfold rank;rewrite Y.
Qed.
Lemma different_bank i j : active st i -> active st j -> (i<j)%nat ->
  RobDispatch.index st i mod 8 <> RobDispatch.index st j mod 8.
Proof.
  intros A B L. rewrite (proj2 (position _ A)),(proj2 (position _ B)).
  pose proof (ordered _ _ _ L (proj2 A)) as M.
  pose proof (range (take st) j) as R. pose proof (range (take st) i) as S.
  destruct B as [J _]. unfold target,RobProgress.address,rank.
  rewrite <- !Znumtheory.Zmod_div_mod by (try lia;exists 16; reflexivity).
  set (x:=RobCursor.head st+(Done.count st+tally (take st) i)).
  set (y:=RobCursor.head st+(Done.count st+tally (take st) j)).
  assert (x<y<x+8) by (unfold x,y;lia).
  pose proof (Z.div_mod x 8 ltac:(lia)). pose proof (Z.div_mod y 8 ltac:(lia)). lia.
Qed.
End Circuit.
Theorem disjoint start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in
  Priority.event (env j) (env (S j)) st i ->
  forall k, active st k -> RobDispatch.index st k <> Z.of_nat (RobPhysical.index st i).
Proof.
  intros L st V k K. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (position d st H k K) as [R Y]. rewrite Y.
  destruct (proj1 (RobProgress.event _ _ _ _ _ L V)) as [_ [_ [_ [_ [_ [_ [_ D]]]]]]].
  exact (D _ R).
Qed.
End RobEnqueue.
