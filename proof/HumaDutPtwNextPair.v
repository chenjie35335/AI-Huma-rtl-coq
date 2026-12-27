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
From Huma Require Import HumaDutPtwNextHistory.
Import PtwHistory.
Module PtwPair.
Definition lower q := q=3 \/ q=4.
Lemma lower_source st : lower (phase st) -> lower (before st).
Proof.
  unfold phase,lower. destruct (grant st); [|auto].
  destruct (before st =? 1),(before st =? 3) eqn:E; try lia.
Qed.
Lemma lower_step st : lower (next_state st) ->
  go st=true \/ lower (phase st).
Proof.
  unfold next_state,lower. destruct (flush st);[lia|]. unfold after_retry.
  intro S0. assert (A:lower (after_event st)).
  { unfold lower. destruct (retry st);[|assumption].
    destruct (after_event st =? 2),(after_event st =? 4) eqn:E;try lia.
  }
  unfold lower,after_event in A. destruct (publish st),(go st);intuition lia.
Qed.

Theorem nonempty start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st := fst (snaps (S j)) in
  lower (state st) -> HumaWalkChecker.dut_descend (saved_raw st)=true.
Proof.
  induction j as [|j IH];intros L st Bound;
    destruct (PtwFsm.step _ _ _ _ L) as (Y & _ & B);
    fold st in Y; rewrite Y in Bound.
  - destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id = false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R in Bound. unfold lower in Bound. lia.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev.
    destruct (PtwReg.step _ _ _ _ L) as (_ & V & _).
    fold st in V. rewrite V. destruct (flag (env (S j)) reset_n_id);[|unfold lower in Bound;lia].
    pose proof (proj1 (PtwNext.on_trace _ _ _ _ Prev)) as D.
    fold (descend (fst (snaps (S j)))) in D.
    destruct (descend (fst (snaps (S j)))) eqn:Q.
    + unfold descend in Q. rewrite !andb_true_iff in Q. tauto.
    + apply IH;[exact Prev|].
      destruct (lower_step _ Bound) as [G|P];[congruence|].
      apply lower_source in P. rewrite B in P.
      destruct (start_walk _);unfold lower in *;lia.
Qed.

Definition parent (snaps:nat->IFF) (i:nat) (data addr:Z) :=
  exists j, (0<j<i)%nat /\
    let old := fst (snaps j) in
    hit old=true /\ top old=true /\ HumaWalkChecker.dut_descend data=true /\
    data=raw old /\ addr=event_addr old /\
    grant_witness snaps j 2 (returned_id old) addr.

Lemma earlier start env snaps k : DutTrace.legal start env snaps k ->
  forall i, (i<=k)%nat -> DutTrace.legal start env snaps i.
Proof.
  intros L i Less. induction Less;[exact L|].
  apply IHLess. exact (DutEdge.previous _ _ _ _ L).
Qed.
Lemma have_parent start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  lower (phase st) -> parent snaps (S j) (saved_raw st) (saved_addr st).
Proof.
  intros L st P. destruct (Stq.on_trace _ _ _ _ L) as [d [H _]].
  apply lower_source in P. pose proof (begin_cycle _ _ H) as B. fold st in B.
  rewrite B in P. destruct (start_walk st); [unfold lower in P;lia|].
  pose proof (nonempty _ _ _ _ L P) as N. fold st in N.
  destruct (proj2 (PtwReg.history _ _ _ _ L)) as [[Z0 _]|(i & Less & En & T & A & X & Y & C & _)].
  - fold st in Z0. rewrite Z0 in N. discriminate.
  - destruct i.
    + destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
      unfold flag,word in En. rewrite Reset in En. discriminate.
    + exists (S i). split;[lia|]. refine (conj T (conj A (conj N (conj Y (conj C _))))).
      pose proof (returned _ _ _ _ (earlier _ _ _ _ L (S i) ltac:(lia)) T) as D.
      fold st in C. rewrite C. rewrite A in D. exact D.
Qed.

Definition two_reads (snaps:nat->IFF) (k:nat) tag :=
  let st:=fst (snaps k) in
  exists i, (0<i<=k)%nat /\
    let src:=fst (snaps i) in
    grant src=true /\ l0 src=true /\ granted_id src=tag /\ port_addr src=event_addr st /\
    parent snaps i (saved_raw st) (saved_addr st) /\
    event_addr st=(page_of (saved_raw st)*1024+vpn src mod 1024)*4 /\
    (forall n,(i<n<=k)%nat -> grant (fst (snaps n))=false).

Lemma continued st : next_state st=4 -> go st=false.
Proof.
  unfold next_state,after_retry,after_event.
  destruct (flush st),(publish st),(retry st),(go st);try reflexivity;discriminate.
Qed.

Lemma second_wait start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in phase st=4 -> two_reads snaps (S j) (current_id st).
Proof.
  induction j as [|j IH]; intros L st Ph;
    unfold two_reads; fold st;
    destruct (Stq.on_trace _ _ _ _ L) as [d [H U]];
    pose proof (begin_cycle _ _ H) as B;fold st in B;
    destruct (grant st) eqn:G.
  1,3: destruct (memory_route _ _ _ _ L G) as [I M];
    pose proof (granted _ _ _ _ L) as A;cbv zeta in A;fold st in I,M,A;
    destruct (transaction _ _ _ _ L) as (_ & _ & _ & L1 & L0);fold st in L1,L0;
    assert (O:l1 st=false /\ l0 st=true) by
      (unfold issue in I;unfold phase in Ph;rewrite G in Ph;
       rewrite L1,L0 in I|-*;destruct (before st =? 1),(before st =? 3);
       try discriminate;auto);
    rewrite G,(proj1 O),(proj2 O) in A;
    pose proof (have_parent _ _ _ _ L (or_intror Ph)) as P;
    eexists;split;[split;[|apply Nat.le_refl];lia|];fold st;
    refine (conj G (conj (proj2 O) (conj _ (conj M (conj P (conj A _))))));
    [unfold current_id;now rewrite G|intros;lia].
  - pose proof (hold st 4 (or_intror eq_refl) Ph G B) as Z0.
    pose proof (proj1 (PtwFsm.step _ _ _ _ L)) as Y. fold st in Y.
    destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id = false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R in Y. lia.
  - pose proof (hold st 4 (or_intror eq_refl) Ph G B) as Z0.
    destruct (PtwFsm.step _ _ _ _ L) as (Y & R & _).
    destruct (PtwReg.step _ _ _ _ L) as (_ & V & T & D).
    fold st in Y,R,V,T,D. destruct (flag (env (S j)) reset_n_id);[|lia].
    pose proof (DutEdge.previous _ _ _ _ L) as Prev.
    pose proof (eq_trans (eq_sym Y) Z0) as Q.
    specialize (IH Prev (stored _ _ (or_intror eq_refl) Q)).
    pose proof (proj1 (PtwNext.on_trace _ _ _ _ Prev)) as GD.
    fold (descend (fst (snaps (S j)))) in GD.
    rewrite <-GD,(continued _ Q) in V,T.
    pose proof (granted _ _ _ _ L) as A;cbv zeta in A;fold st in A;rewrite G in A.
    unfold current_id at 1. rewrite G,A,R,D,V,T.
    destruct IH as (i & Less & Gr & Lo & Id & Port & P & Addr & Tail).
    exists i. split;[lia|].
    refine (conj Gr (conj Lo (conj Id (conj Port (conj P (conj Addr _)))))).
    intros n N. destruct (Nat.eq_dec n (S (S j))) as [->|Ne];[exact G|apply Tail;lia].
Qed.
Theorem child_response start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st := fst (snaps (S j)) in
  hit st=true -> top st=false -> two_reads snaps (S j) (returned_id st).
Proof.
  intros L st H T. destruct (transaction _ _ _ _ L) as (M & V & _).
  fold st in M,V. rewrite M in H. rewrite V in T. unfold active in H.
  rewrite T in H. apply andb_true_iff in H as [X Y]. apply andb_true_iff in X as [_ K].
  unfold match_id in Y. apply Z.eqb_eq in Y. change (returned_id st=current_id st) in Y.
  rewrite Y. exact (second_wait _ _ _ _ L (proj1 (Z.eqb_eq _ _) K)).
Qed.
End PtwPair.
