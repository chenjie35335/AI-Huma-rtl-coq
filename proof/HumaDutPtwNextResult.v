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
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
Module PtwResult.
Definition upper z := negb (bitSlice z 64 65 =? 1).
Definition final_pte z := if upper z then bitSlice z 65 97 else bitSlice z 0 32.
Definition result z := HumaPtw.dut_kind (final_pte z) (upper z).
Definition value_of x (l:bool) q :=
  let f:=classified x l in
  match q with
  | Fault=>Z.b2z f
  | Page=>if f then 0 else bitSlice x 10 30
  | Perm=>if f then 0 else bitSlice x 0 8
  | Level=>if f then 0 else Z.b2z l
  end.

Lemma address start env snaps j :
  DutTrace.legal start env snaps j ->
  let st:=fst (snaps j) in
  upper (response st) = top st /\ final_pte (response st)=raw st.
Proof.
  intros L st. destruct (PtwPacket.pins _ _ _ _ L) as (_ & _ & X & B & _ & Y).
  fold st in X,B,Y. unfold final_pte,upper,first_data,last_data in *.
  rewrite B,X,Y. destruct (top st);split;reflexivity.
Qed.
Lemma values d st q : observed d st -> routed d st -> load st q=value_of (raw st) (top st) q.
Proof.
  intros H U. pose proof (proj1 (labels _ _ H U)) as F.
  unfold value_of. rewrite <-F. destruct q.
  - pose proof (tap_bit _ _ H 328472 817 478 ltac:(vm_compute;auto)) as A.
    change (word st 328472=Z.b2z (flag st 328472)).
    exact (MatchFtqBus.same _ _ _ _ _ (ReadTree.good_bit _ _ _ _ A)).
  - exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H 177446 817 562 20 328472 (RV.lit 20 0)
      (tap_expr 20 (Tap 280994 32 (Some 10) 358 491)) (faulty st) 0 _
      ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 328472 817 478 ltac:(vm_compute;auto))
      ltac:(split;[lia|reflexivity]) (good_tap _ _ H 20 (Tap 280994 32 (Some 10) 358 491) ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)))).
  - exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H 177447 817 563 8 328472 (RV.lit 8 0)
      (tap_expr 8 (Tap 280994 32 (Some 0) 358 491)) (faulty st) 0 _
      ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 328472 817 478 ltac:(vm_compute;auto))
      ltac:(split;[lia|reflexivity]) (good_tap _ _ H 8 (Tap 280994 32 (Some 0) 358 491) ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)))).
  - exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H 177448 817 564 1 328472 (RV.lit 1 0)
      (node 177481) (faulty st) 0 _
      ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 328472 817 478 ltac:(vm_compute;auto))
      ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto))))).
Qed.
Lemma publishing start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  push st (client_of b)=true -> result (response st)<>HumaPtw.Table /\
    forall q, load st q=value_of (final_pte (response st)) (upper (response st)) q.
Proof.
  intros L st P. destruct (address _ _ _ _ L) as [A B]. fold st in A,B.
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
  unfold result. rewrite A,B. split;[|intros;apply (values _ _ _ H U)].
  destruct (top st) eqn:T.
  - intro K. apply HumaWalkPte.classifier_pointer in K.
    assert (W:client_of b=dtlb \/ client_of b=itlb) by (destruct b;[right|left];reflexivity).
    rewrite (dispatch _ _ H U _ W) in P. unfold authorized in P. rewrite T,K in P.
    destruct (hit st);discriminate.
  - unfold HumaPtw.dut_kind. destruct (HumaPtw.bad_pte (raw st)),(HumaPtw.encoded (raw st)),(HumaPtw.mismatch (raw st) false);discriminate.
Qed.

Definition captured st b z :=
  result z<>HumaPtw.Table /\
  forall q, saved st b q=value_of (final_pte z) (upper z) q.
Theorem invariant start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in PtwValid.ready st (PtwKeep.cust b)=true ->
  captured st b (PtwAligned.packet st b).
Proof.
  destruct (PtwKeep.connection b) as [E W]. pose proof (proj1 W) as C. rewrite E in C.
  induction j as [|j IH]; intros L after R;
    unfold after,PtwAligned.packet in *; rewrite (PtwValid.valid_update _ _ _ _ _ L W) in R;
    rewrite (PtwSave.update _ _ _ _ _ L C).
  - destruct L as (m & ins & outs & rows & M & I & P & T & _ & [_ Reset] & _).
    unfold flag,word in R. rewrite Reset in R. discriminate.
  - pose proof (DutEdge.previous _ _ _ _ L) as Prev.
    destruct (flag (env (S j)) reset_n_id) eqn:En;[|discriminate].
    unfold PtwValid.reserve in R. rewrite E in R. unfold incoming.
    destruct (cancelled _ _) eqn:Cancel;[discriminate|].
    destruct (push _ _) eqn:P.
    + destruct (publishing _ _ _ _ _ Prev P) as [T V].
      split;[exact T|]. intro q. rewrite (PtwPayload.update _ _ _ _ _ _ L),En,P. exact (V q).
    + destruct (released _ _) eqn:F.
      * rewrite andb_false_r in R. discriminate.
      * rewrite andb_true_r in R. destruct (IH Prev R) as [T V].
        split;[exact T|]. intro q. rewrite (PtwPayload.update _ _ _ _ _ _ L),En,P. exact (V q).
Qed.

(* On either TLB the final PTE is a structural fault or a leaf. The
   structural classification deliberately precedes A/D and privilege
   checks. Reserved bits on an earlier pointer are tracked separately. *)
Theorem response_spec start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in let z:=PtwAligned.packet st b in
  let x:=final_pte z in let l:=upper z in
  PtwValid.ready st (PtwKeep.cust b)=true ->
  (HumaPtw.sv32_kind x l=HumaPtw.Invalid /\ saved st b Fault=1 /\
    saved st b Page=0 /\ saved st b Perm=0 /\ saved st b Level=0) \/
  (HumaPtw.sv32_kind x l=HumaPtw.Leaf /\ saved st b Fault=0 /\
    saved st b Page=bitSlice x 10 30 /\ saved st b Perm=bitSlice x 0 8 /\
    saved st b Level=Z.b2z l).
Proof.
  intros L st z x l R. destruct (invariant _ _ _ _ _ L R) as [T V].
  fold st z in T,V. unfold result in T. fold x l in T,V.
  rewrite !V, HumaPtw.pointer_gap. unfold value_of,classified.
  destruct (HumaPtw.dut_kind x l);[left|contradiction|right];repeat split.
Qed.
End PtwResult.
