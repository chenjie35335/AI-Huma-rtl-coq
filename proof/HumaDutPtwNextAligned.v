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
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextOwner.
Import PtwInflight.
From Huma Require Import HumaDutPtwNextTags.
Import PtwTags.
From Huma Require Import HumaDutPtwNextStable.
From Huma Require Import HumaDutPtwNextValid.
From Huma Require Import HumaDutPtwNextContext HumaDutPtwNextKeep HumaDutPtwNextObserved.
Import PtwContext PtwKeep PtwObserved HumaWalkChecker.
Module PtwAligned.
Definition consistent z r v :=
  bitSlice z 129 130 = 1 /\
  bitSlice z 97 129 = (r*1024+v/1024)*4 /\
  bitSlice z 64 65 = Z.b2z (dut_descend (pte z)) /\
  (dut_descend (pte z)=true -> bitSlice z 32 64=(page_of (pte z)*1024+v mod 1024)*4).
Lemma publishing start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  push st (client_of b)=true ->
  owner_i st=b /\ consistent (response st) (root st) (vpn st).
Proof.
  intros L st Push. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
  assert (W:client_of b=dtlb \/ client_of b=itlb) by (destruct b;[right|left];reflexivity).
  rewrite (dispatch _ _ H U _ W) in Push.
  destruct (PtwResponse.decode _ _ _ _ _ L Push) as [(V & A & X & B & Y & _) D].
  unfold authorized in Push. rewrite !andb_true_iff in Push. destruct Push as [[Hit _] Own].
  split;[destruct b,(owner_i st);try reflexivity;discriminate|].
  destruct (PtwContext.invariant _ _ _ _ L) as (P & Q & T).
  destruct (transaction _ _ _ _ L) as (F & Top & _).
  fold st in V,A,X,B,Y,P,Q,T,F,Top. rewrite F in Hit.
  unfold PtwHit.active in Hit. rewrite !andb_true_iff in Hit. destruct Hit as [[_ Wait] _].
  unfold consistent,pte. rewrite X,B,A,Y. unfold first_addr,first_data,last_addr.
  destruct (top st) eqn:Upp.
  - pose proof (proj1 (Z.eqb_eq _ _) (eq_sym Top)) as J. rewrite (P J).
    split;[exact V|]. split;[reflexivity|]. split;[reflexivity|].
    fold st in D. rewrite Upp in D. destruct D as [D _]. unfold first_data in D. rewrite Upp in D. congruence.
  - rewrite <-Top in Wait. apply Z.eqb_eq in Wait.
    rewrite (Q (or_intror Wait)), (T Wait). split;[exact V|]. repeat split;reflexivity.
Qed.

Definition packet st b := record st (client_of b).
Theorem aligned start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st (cust b)=true ->
  consistent (packet st b) (stored_r st b) (stored_v st b).
Proof.
  destruct (connection b) as [E W]. pose proof (proj1 W) as C. rewrite E in C.
  induction j as [|j IH]; intros L after R;
    unfold after,packet in *; rewrite (PtwValid.valid_update _ _ _ _ _ L W) in R;
    rewrite (update _ _ _ _ _ L C).
  - destruct L as (m & ins & outs & rows & M & I & P & T & _ & [_ Reset] & _).
    unfold flag,word in R. rewrite Reset in R. discriminate.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev.
    destruct (flag (env (S j)) reset_n_id) eqn:En;[|discriminate].
    unfold PtwValid.reserve in R. rewrite E in R. unfold incoming.
    destruct (cancelled _ _) eqn:Cancel;[discriminate|].
    destruct (push _ _) eqn:P.
    + destruct (publishing _ _ _ _ _ Prev P) as [O T].
      destruct (capture_owner _ _ _ _ L En) as [V G]. rewrite O in V,G. rewrite V,G. exact T.
    + destruct (released _ _) eqn:F.
      * rewrite andb_false_r in R. discriminate.
      * destruct (keep_tags _ _ _ _ _ L En F) as [V G]. rewrite V,G.
        rewrite andb_true_r in R. exact (IH Prev R).
Qed.

(* Build the translation witness directly from client flip-flops.
   Only retirement transport is needed for the observation lemma. *)
Definition translation st b ask address sat :=
  Build_Translation ask address sat (stored_r st b) (stored_v st b) (pte (packet st b)).
Lemma pins z r v ask address sat s p q :
  consistent z r v -> delivered s p q z ->
  HumaWalkPte.observed_trace s p q (Build_Translation ask address sat r v (pte z)).
Proof.
  intros (V & A & B & Y) (C & D & E & F) Req.
  cbn [raw_l1 witness_root witness_vpn].
  assert (T:0<=pte z<2^32) by (exact (bitSlice_bounds 65 97 z)).
  destruct (HumaPtw.pte_all_inputs (pte z) true T) as [snap [Cycle _]].
  destruct (HumaWalkPte.classifier_cycle _ _ T Cycle) as [P Q].
  exists snap,(dut_descend (pte z)),(page_of (pte z)).
  refine (conj T (conj Cycle (conj P (conj Q _)))).
  rewrite V in C. rewrite A in D. rewrite B in E.
  split;[exact C|]. split;[exact D|]. split.
  - destruct (dut_descend (pte z));exact E.
  - intro G. rewrite (Y G) in F. exact F.
Qed.
Theorem observed_response start env snaps j b ask address sat s p q :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  (ask=true -> PtwValid.ready st (cust b)=true /\ delivered s p q (packet st b)) ->
  HumaWalkPte.observed_trace s p q (translation st b ask address sat).
Proof.
  intros L st Delivered Req. destruct (Delivered Req) as [V D].
  exact (pins _ _ _ ask address sat _ _ _ (aligned _ _ _ _ _ L V) D Req).
Qed.
End PtwAligned.
