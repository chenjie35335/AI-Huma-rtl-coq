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
Module PtwFlush.
Definition current st := client_of (owner_i st).
Lemma which st : current st=dtlb \/ current st=itlb.
Proof. unfold current. destruct (owner_i st);[right|left];reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma cancel_selected : B 177507 (cancelled st (current st)).
Proof.
  apply (compute _ _ H 177507 1 807 428
    (VExprBinOp VBinShr (join 2 1 (node 160127) (node 94050))
      (VExprBinOp VBinMul (node 177462) (RV.num 1))) _ ltac:(vm_compute;reflexivity)).
  pose proof (tap_bit _ _ H 177462 807 397 ltac:(vm_compute;auto)) as O.
  pose proof (tap_bit _ _ H 160127 96 136 ltac:(vm_compute;auto)) as I.
  pose proof (tap_bit _ _ H 94050 302 529 ltac:(vm_compute;auto)) as D.
  unfold ev,RV.resize,join,RV.cast,node,current,owner_i,cancelled. cbn [evalExpr].
  unfold PhysicalGuard.read in O,I,D. rewrite O,I,D.
  destruct (flag st 177462);cbn [client_of itlb dtlb cancel id];
    destruct (flag st 160127),(flag st 94050);reflexivity.
Qed.
Lemma running : after_retry st<>0 -> B 177506 true.
Proof.
  intro T. destruct (replay _ _ H U) as [W A].
  apply (compute _ _ H 177506 1 819 562 (VExprUniOp VUniOr (node 328441)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr].
  unfold ev,node in A. cbn [evalExpr] in A. rewrite A.
  change (0<=after_retry st<8) in W. generalize T W. generalize (after_retry st).
  intros z J K. assert (z=1 \/ z=2 \/ z=3 \/ z=4 \/ z=5 \/ z=6 \/ z=7) as C by lia.
  destruct C as [->|[->|[->|[->|[->|[->| ->]]]]]];reflexivity.
Qed.
Lemma publish_selected : push st (current st) = publish st.
Proof.
  rewrite (dispatch _ _ H U _ (which st)).
  pose proof (ReadRoute.bit_value _ _ _ _ (land _ _ H 177501 817 729 (node 177479) (node 177500) _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177479 812 389 ltac:(vm_compute;auto)) (done _ _ H U))) as T.
  unfold publish,authorized,current. rewrite T. destruct (owner_i st);rewrite andb_true_r;reflexivity.
Qed.
Lemma live : next_state st<>0 -> cancelled st (current st)=false /\ push st (current st)=false.
Proof.
  unfold next_state. destruct (flush st) eqn:F; [contradiction|].
  intro A. split.
  - exact (eq_trans (eq_sym (ReadRoute.bit_value _ _ _ _ (land _ _ H 177508 819 714
     (node 177506) (node 177507) _ _ ltac:(vm_compute;reflexivity) (running A) cancel_selected))) F).
  - rewrite publish_selected. unfold after_retry,after_event in A.
    destruct (publish st), (retry st);try reflexivity;contradiction.
Qed.
End Logic.
End PtwFlush.
