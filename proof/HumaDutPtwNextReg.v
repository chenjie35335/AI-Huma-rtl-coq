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
Module PtwReg.
Definition updated st next (en:bool) :=
  ppn next = (if en then if descend st then page_of (raw st) else ppn st else 0) /\
  saved_raw next = (if en then if descend st then raw st else saved_raw st else 0) /\
  saved_addr next = (if en then if descend st then event_addr st else saved_addr st else 0) /\
  grant_addr next = (if en then event_addr st else 0).

Lemma transfer d st other after en : observed d st -> routed d st ->
  rd d st 2 = value 1 (Z.b2z en) ->
  observed other st -> DutEdge.updates other st after -> updated st after en.
Proof.
  intros H U R J D.
  destruct wired as (P & A & S & G).
  assert (B:PhysicalGuard.read d st 177502 (descend st)).
  { destruct (decision d st H U) as [Y X]. rewrite Y in X.
    unfold go in X. unfold descend. rewrite <-X.
    exact (tap_bit _ _ H 177502 816 220 ltac:(vm_compute;auto)). }
  assert (Page : good d st 20 (tap_expr 20 (Tap 280994 32 (Some 10) 358 491)) (page_of (raw st))).
  { pose proof (good_tap d st H 20 (Tap 280994 32 (Some 10) 358 491) ltac:(lia)
     ltac:(vm_compute;repeat constructor;discriminate)) as Q.
    change (good d st 20 (tap_expr 20 (Tap 280994 32 (Some 10) 358 491)) (bitSlice (raw st) 10 30)) in Q.
    rewrite bitSlice_alt in Q by lia. exact Q. }
  pose proof (PhysicalPc.get _ _ H 341012 32 810 71 ltac:(vm_compute;auto)) as Addr.
  split.
  - apply (advance d st other after en H U R J D p 20 _ P ltac:(lia)).
    exact (LoadLogic.mux d st H 328411 816 582 20 177502 (tap_expr 20 (Tap 280994 32 (Some 10) 358 491)) (node 271568) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) B Page
      (PhysicalPc.get _ _ H 271568 20 874 316 ltac:(vm_compute;auto))).
  - split.
    + apply (advance d st other after en H U R J D r 32 _ S ltac:(lia)).
      exact (LoadLogic.mux d st H 341001 816 584 32 177502 (node 280994) (node 232808) _ _ _
        ltac:(vm_compute;reflexivity) ltac:(lia) B
        (PhysicalPc.get _ _ H 280994 32 358 491 ltac:(vm_compute;auto))
        (PhysicalPc.get _ _ H 232808 32 846 842 ltac:(vm_compute;auto))).
    + split.
      * apply (advance d st other after en H U R J D a 32 _ A ltac:(lia)).
        exact (LoadLogic.mux d st H 341005 816 585 32 177502 (node 341012) (node 232807) _ _ _
          ltac:(vm_compute;reflexivity) ltac:(lia) B Addr
          (PhysicalPc.get _ _ H 232807 32 846 841 ltac:(vm_compute;auto))).
      * exact (advance d st other after en H U R J D g 32 _ G ltac:(lia) Addr).
Qed.

Theorem step start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  updated (fst (snaps j)) (fst (snaps (S j))) (flag (env j) reset_n_id).
Proof.
  intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  refine (transfer d _ a0 _ _ H _ _ J D).
  - intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X).
  - destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d (fst (snaps j)) 2 = sfind 2 (env j)) in Z0.
    unfold flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity.
Qed.

(* A retained nonempty root record has a real source event, including
   failed/replayed requests in between. The same event supplied l1_ppn_q.
   Inactive history is represented by the all-zero reset triple. *)
Definition provenance (env : nat -> State) (snaps : nat -> IFF) (k:nat) :=
  let cur := fst (snaps k) in
  ppn cur = page_of (saved_raw cur) /\
  ((saved_raw cur = 0 /\ saved_addr cur = 0) \/
    exists j, (j < k)%nat /\ flag (env j) reset_n_id = true /\
      let old := fst (snaps j) in
      hit old = true /\ top old = true /\ HumaWalkChecker.dut_descend (raw old) = true /\
      saved_raw cur = raw old /\ saved_addr cur = event_addr old /\
      (forall i, (j < i < k)%nat -> flag (env i) reset_n_id = true /\ descend (fst (snaps i)) = false)).

Theorem history start env snaps j :
  DutTrace.legal start env snaps (S j) -> provenance env snaps (S j).
Proof.
  induction j as [|j IH]; intro L.
  - destruct (step _ _ _ _ L) as (P & V & A & _).
    destruct L as (m & ins & outs & rows & M & I & O & T & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id = false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R in P,V,A. unfold provenance. rewrite P,V,A. split; [reflexivity|auto].
  - specialize (IH (DutEdge.previous _ _ _ _ L)).
    destruct (step _ _ _ _ L) as (P & V & A & _).
    unfold provenance in *. destruct IH as [E I].
    rewrite P,V,A. destruct (flag (env (S j)) reset_n_id) eqn:R; [|split; [reflexivity|auto]].
    destruct (descend (fst (snaps (S j)))) eqn:G.
    + split; [reflexivity|right]. exists (S j). split; [lia|].
      split; [exact R|]. unfold descend in G. rewrite !andb_true_iff in G.
      destruct G as (T & K & X). repeat split; try assumption; lia.
    + split; [exact E|]. destruct I as [Z0|(i & Less & En & T & K & X & Y & B & Tail)].
      * now left.
      * right. exists i. split; [lia|]. split; [exact En|].
        refine (conj T (conj K (conj X (conj Y (conj B _))))).
        intros u Range. destruct (Nat.eq_dec u (S j)) as [->|N]; [now split|apply Tail;lia].
Qed.
End PtwReg.
