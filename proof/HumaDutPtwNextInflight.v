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
Module PtwInflight.
Record line := Line { client:row; ff:storage; enabled:link; stop:link; keep_d:link }.
Definition di := Line dtlb (Path (L 271551 874 299) (L 328629 819 100) (L 328625 818 920)
  (L 381166 8 570) (L 328624 818 748) (L 177424 818 434))
  (L 177421 807 432) (L 177422 817 963) (L 177423 818 141).
Definition ii := Line itlb (Path (L 271560 874 308) (L 328549 819 101) (L 328545 818 922)
  (L 381129 8 533) (L 328544 818 750) (L 177443 818 436))
  (L 177440 807 434) (L 177441 817 965) (L 177442 818 143).
Definition at_client st := if owner_i st then ii else di.
Definition sel c := Tap 328504 2 (Some (channel c)) 807 399.
Definition valid_line r :=
  let c:=client r in let f:=ff r in
  wired c /\ connected f 1 /\ proper 1 (sel c) /\
  drives (enabled r) 1 (VExprBinOp VBinLOr (op (out_q f)) (tap_expr 1 (sel c))) /\
  drives (stop r) 1 (VExprUniOp VUniNot (ctl (channel c))) /\
  drives (keep_d r) 1 (VExprBinOp VBinLAnd (op (enabled r)) (op (stop r))) /\
  drives (data f) 1 (VExprCond (op (cancel c)) (RV.lit 1 0) (op (keep_d r))).
Lemma certified : valid_line di /\ valid_line ii.
Proof.
  split;split;[exact (proj1 circuits)| |exact (proj2 circuits)|];vm_compute;repeat constructor;discriminate.
Qed.
Definition flying st r := flag st (id (out_q (ff r))).
Definition inflight_d st r :=
  negb (cancelled st (client r)) &&
    ((flying st r || picked st (client r)) && negb (push st (client r))).
Lemma equation d st r : observed d st -> valid_line r ->
  PhysicalGuard.read d st (id (data (ff r))) (inflight_d st r).
Proof.
  intros H ((Base & C0 & _ & T & _) & F & P & A & B & C & D).
  assert (Q:atwidth (out_q (ff r)) 1) by (unfold atwidth,located;rewrite (proj1 F);split;reflexivity).
  pose proof (lor _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ Q) (RobFlags.bit_at _ _ H _ P)) as G.
  pose proof (invert _ _ H _ _ _ _ _ B (RobFlags.bit_at _ _ H _ T)) as N.
  pose proof (land _ _ H _ _ _ _ _ _ _ C G N) as K.
  exact (gate_drop _ _ H _ _ _ _ _ _ _ D (tap_bit _ _ H _ _ _ C0) K).
Qed.
Lemma needs_walk start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  next_state st<>0 -> start_walk st=false -> state st<>0.
Proof.
  intros L st N F Z0. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (begin_cycle _ _ H) as B. fold st in B. rewrite F,Z0 in B.
  assert (A:phase st=0) by (unfold phase;rewrite B;destruct (grant st);reflexivity).
  destruct (transaction _ _ _ _ L) as (_ & _ & G & _). fold st in G.
  rewrite A in G. unfold next_state,after_retry,after_event in N. rewrite A,G in N.
  destruct (valid st),(retry st),(publish st),(flush st);contradiction.
Qed.

Lemma row_current st : client (at_client st) = current st.
Proof. unfold at_client,current. destruct (owner_i st);reflexivity. Qed.
Theorem invariant start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in state st<>0 -> flying st (at_client st)=true.
Proof.
  induction j as [|j IH]; intros L st W;
    destruct (continuing _ _ _ _ L W) as (En & N & _ & O).
  - destruct L as (m & ins & outs & rows & M & I & P & E & _ & [_ Reset] & _).
    unfold flag,word in En. rewrite Reset in En. discriminate.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev. set (old:=fst (snaps (S j))) in *.
    destruct (Stq.on_trace _ _ _ _ Prev) as [d [H U]].
    destruct (live _ _ H U N) as [C P]. pose proof (selected _ _ H) as A.
    fold old in H,U,C,P,A. fold (current old) in A. fold st in O.
    assert (T:at_client st=at_client old) by (unfold at_client;rewrite O;reflexivity).
    assert (V:valid_line (at_client old)) by
      (unfold at_client;destruct (owner_i old);[exact (proj2 certified)|exact (proj1 certified)]).
    rewrite T. unfold flying at 1. unfold st.
    rewrite (stored_bit _ _ _ _ _ (inflight_d old (at_client old)) L (proj1 (proj2 V))
      (fun e G _ => equation e old _ G V)).
    unfold inflight_d. rewrite En,row_current,C,P,A.
    destruct (start_walk old) eqn:S0.
    + rewrite orb_true_r. reflexivity.
    + rewrite (IH Prev (needs_walk _ _ _ _ Prev N S0)). reflexivity.
Qed.
End PtwInflight.
