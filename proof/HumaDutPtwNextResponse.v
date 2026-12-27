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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
Module PtwResponse.
Definition packet_origin (snaps:nat->IFF) k z :=
  let st:=fst (snaps k) in
  PtwPacket.fields z (first_addr st) (first_data st)
    (Z.b2z (HumaWalkChecker.dut_descend (first_data st))) (last_addr st) (last_data st) /\
  (if top st then
      HumaWalkChecker.dut_descend (first_data st)=false /\
      grant_witness snaps k 2 (returned_id st) (first_addr st)
   else
      HumaWalkChecker.dut_descend (first_data st)=true /\
      two_reads snaps k (returned_id st)).

Lemma decode start env snaps j c :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  authorized st c=true -> packet_origin snaps (S j) (response st).
Proof.
  intros L st A. unfold authorized in A. rewrite !andb_true_iff in A.
  destruct A as [[H N] _].
  pose proof (PtwPacket.pins _ _ _ _ L) as P. cbv zeta in P. fold st in P.
  unfold packet_origin. fold st.
  assert (D:HumaWalkChecker.dut_descend (first_data st)=negb (top st)).
  { unfold first_data. destruct (top st) eqn:T.
    - exact (proj1 (negb_true_iff _) N).
    - destruct (child_response _ _ _ _ L H T) as (i & _ & _ & _ & _ & _ & Parent & _).
      destruct Parent as (u & _ & _ & _ & V & _). exact V. }
  rewrite D. split; [exact P|].
  destruct (top st) eqn:T.
  - split; [reflexivity|]. pose proof (returned _ _ _ _ L H) as G.
    fold st in G. unfold first_addr. rewrite T in G|-*. exact G.
  - split;[reflexivity|exact (child_response _ _ _ _ L H T)].
Qed.

Definition present (snaps:nat->IFF) c k :=
  let st:=fst (snaps k) in
  record st c = 0 \/
  exists j, (0<j<k)%nat /\
    authorized (fst (snaps j)) c=true /\
    cancelled (fst (snaps j)) c=false /\
    packet_origin snaps j (record st c) /\
    (forall n, (j<n<k)%nat ->
      let u:=fst (snaps n) in
      cancelled u c=false /\ push u c=false /\ released u c=false).

Theorem retained start env snaps j c :
  DutTrace.legal start env snaps (S j) ->
  (c=dtlb \/ c=itlb) -> present snaps c (S j).
Proof.
  intro L. intro C.
  assert (W:wired c) by (destruct C as [-> | ->];[exact (proj1 circuits)|exact (proj2 circuits)]).
  induction j as [|j IH]; unfold present; rewrite (update _ _ _ _ _ L W).
  - destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id=false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R. now left.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev. specialize (IH Prev).
    destruct (flag (env (S j)) reset_n_id); [|now left]. unfold incoming.
    destruct (cancelled (fst (snaps (S j))) c) eqn:Cancel; [now left|].
    destruct (push (fst (snaps (S j))) c) eqn:Publish.
    + right. exists (S j). split;[lia|].
      destruct (Stq.on_trace _ _ _ _ Prev) as [d [H U]].
      rewrite (dispatch _ _ H U c C) in Publish.
      refine (conj Publish (conj Cancel (conj (decode _ _ _ _ _ Prev Publish) _))).
      intros n A. lia.
    + destruct (released (fst (snaps (S j))) c) eqn:Release;[now left|].
      destruct IH as [E | (i & Less & Grant & Keep & Rec & Tail)].
      * now left.
      * right. exists i. split;[lia|]. refine (conj Grant (conj Keep (conj Rec _))).
        intros n N. destruct (Nat.eq_dec n (S j)) as [-> | Ne];[auto|apply Tail;lia].
Qed.

Theorem both_clients start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  present snaps dtlb (S j) /\ present snaps itlb (S j).
Proof.
  intro L. split;apply (retained _ _ _ _ _ L);auto.
Qed.
End PtwResponse.
