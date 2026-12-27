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
Module PtwHistory.
Definition waiting (q:Z) := q=2 \/ q=4.
Definition bus_address st :=
  if l1 st then (root st*1024+vpn st/1024)*4
  else (page_of (saved_raw st)*1024+vpn st mod 1024)*4.

(* A returned word can use a same-cycle grant. Otherwise it uses the most
   recent actual grant's ID and address. A wakeup discards the old wait. *)
Definition grant_witness (snaps:nat->IFF) (k:nat) (q tag address:Z) :=
  exists i, (0<i<=k)%nat /\
    let src := fst (snaps i) in
    grant src=true /\ (l1 src = (q =? 2)) /\ (l0 src = (q =? 4)) /\
    granted_id src=tag /\ port_addr src=address /\ address = bus_address src /\
    (forall n, (i<n<=k)%nat -> grant (fst (snaps n))=false).

Lemma stored st q : waiting q -> next_state st=q -> phase st=q.
Proof.
  intros W S. unfold next_state in S.
  destruct (flush st);[unfold waiting in W;lia|]. unfold after_retry in S.
  assert (A:after_event st=q).
  { destruct (retry st); [|exact S].
    destruct (after_event st =? 2),(after_event st =? 4);unfold waiting in W;lia. }
  unfold after_event in A. destruct (publish st),(go st);unfold waiting in W;lia.
Qed.
Lemma hold st q : waiting q -> phase st=q -> grant st=false ->
  before st=(if start_walk st then 1 else state st) -> state st=q.
Proof.
  intros W S G B. unfold phase in S. rewrite G,B in S.
  destruct (start_walk st);unfold waiting in W;lia.
Qed.

Theorem waited start env snaps j q :
  DutTrace.legal start env snaps (S j) -> waiting q ->
  let st:=fst (snaps (S j)) in phase st=q ->
  grant_witness snaps (S j) q (current_id st) (event_addr st).
Proof.
  induction j as [|j IH]; intros L W st Ph;
    pose proof (PtwAddress.granted _ _ _ _ L) as A;
    pose proof (PtwRoute.memory_route _ _ _ _ L) as T;
    destruct (PtwHit.transaction _ _ _ _ L) as (_ & _ & _ & L1 & L0);
    destruct (Stq.on_trace _ _ _ _ L) as [d [H U]];
    pose proof (begin_cycle _ _ H) as B;
    cbv zeta in A,T;fold st in A,T,L1,L0,B;
    destruct (grant st) eqn:G.
  1,3: destruct (T eq_refl) as [I P]; unfold issue in I;
    rewrite I in A; change (event_addr st = bus_address st) in A;
    unfold phase in Ph; rewrite G in Ph;
    assert (C:l1 st = (q =? 2) /\ l0 st = (q =? 4)) by
      (rewrite L1,L0 in I|-*;
       destruct (before st =? 1) eqn:One,(before st =? 3) eqn:Three;
       try discriminate; try (apply Z.eqb_eq in One;apply Z.eqb_eq in Three;lia);
       subst q;split;reflexivity);
    unfold current_id;rewrite G; unfold grant_witness; eexists; split;
      [split;[|apply Nat.le_refl];lia|];
    fold st; refine (conj G (conj (proj1 C) (conj (proj2 C) (conj eq_refl (conj P (conj A _))))));
    intros;lia.
  - pose proof (hold _ _ W Ph G B) as Z0.
    pose proof (proj1 (PtwFsm.step _ _ _ _ L)) as Y. fold st in Y.
    destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id = false) by (unfold flag,word;rewrite Reset;reflexivity).
    rewrite R in Y. unfold waiting in W;lia.
  - pose proof (hold _ _ W Ph G B) as Z0.
    destruct (PtwFsm.step _ _ _ _ L) as (Y & R & _).
    destruct (PtwReg.step _ _ _ _ L) as (_ & _ & _ & D).
    fold st in Y,R,D. destruct (flag (env (S j)) reset_n_id);[|unfold waiting in W;lia].
    specialize (IH (DutEdge.previous _ _ _ _ L) W (stored _ _ W (eq_trans (eq_sym Y) Z0))).
    unfold current_id at 1. rewrite G,A,R,D.
    destruct IH as (i & O & V & X & K & F & M & Z1 & Tail).
    exists i. split; [lia|]. refine (conj V (conj X (conj K (conj F (conj M (conj Z1 _)))))).
    intros n N. destruct (Nat.eq_dec n (S (S j))) as [-> | Ne]; [exact G|apply Tail;lia].
Qed.

Theorem returned start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st := fst (snaps (S j)) in
  hit st = true ->
  grant_witness snaps (S j) (if top st then 2 else 4) (returned_id st) (event_addr st).
Proof.
  intros L st A. destruct (transaction _ _ _ _ L) as (T & V & _).
  fold st in T,V. rewrite T in A. unfold active in A.
  apply andb_true_iff in A as [Q ID]. apply andb_true_iff in Q as [_ W].
  unfold match_id in ID. apply Z.eqb_eq in ID. change (returned_id st = current_id st) in ID.
  rewrite ID,V. destruct (phase st =? 2) eqn:P.
  - exact (waited _ _ _ _ 2 L (or_introl eq_refl) (proj1 (Z.eqb_eq _ _) P)).
  - exact (waited _ _ _ _ 4 L (or_intror eq_refl) (proj1 (Z.eqb_eq _ _) W)).
Qed.
End PtwHistory.
