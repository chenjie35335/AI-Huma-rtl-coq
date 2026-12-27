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
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutMatchFtqLogic HumaDutMatchDiagTrace
  HumaDutPtwNextDirect.
Import ArbBus StqWrite.
From Huma Require Import HumaDutPtwNextRefill.
Import PtwRefill.
From Huma Require Import HumaDutPtwNextSource HumaDutPtwNextArray.
Module PtwEnable.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Lemma allow : field_at st 329872 61=1 -> F 271565=true.
Proof.
  pose proof (tap_bit _ _ H 160081 360 596 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 160082 360 597 ltac:(vm_compute;auto)) as B.
  pose proof (tap_bit _ _ H 160083 360 598 ltac:(vm_compute;auto)) as C.
  rewrite (PtwRefill.guard _ _ H 329872 391 751 160081 360 596 latch 329864 389 155 61
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160081);[exact (PtwSource.from_client _ _ H)|].
  rewrite (PtwRefill.pass _ _ H U 329864 389 155 160081 381581 329863 122 985 387 271 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.guard _ _ H 329863 387 271 160082 360 597 latch 329849 385 4 61
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160082);[exact (PtwSource.from_client _ _ H)|].
  rewrite (PtwRefill.pass _ _ H U 329849 385 4 160081 381573 329848 122 977 383 842 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329848 383 842 160082 381572 329847 122 976 381 664 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.guard _ _ H 329847 381 664 160083 360 598 latch 329731 380 517 61
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160083);[exact (PtwSource.from_client _ _ H)|].
  rewrite (PtwRefill.pass _ _ H U 329731 380 517 160081 381494 329730 122 898 378 367 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329730 378 367 160082 381493 329729 122 897 365 299 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.pass _ _ H U 329729 365 299 160083 381492 329728 122 896 361 3 61
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  rewrite (through _ _ H 329728 361 3 (node 160114) (Wire 122 (Tap 330096 122 None 246 138)) latch _ 61
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat split) (proj1 ports) eq_refl
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))).
  destruct (F 160114);[exact (PtwSource.last _ _ H U)|exact (PtwSource.from_client _ _ H)].
Qed.
Lemma writing : PhysicalGuard.is_bit d st 2 ->
  PtwArray.enabled st=true -> PtwValid.ready st PtwValid.inst_c=true.
Proof.
  intros [rst R]. pose proof (RobFlags.bit_at _ _ H (Tap 329872 122 (Some 61) 391 751)
    ltac:(vm_compute;repeat constructor;discriminate)) as X.
  pose proof (land _ _ H 159325 393 174 (tap_expr 1 (Tap 329872 122 (Some 61) 391 751)) (node 159324) _ _
    ltac:(vm_compute;reflexivity) X (tap_bit _ _ H 159324 14 180 ltac:(vm_compute;auto))) as V.
  pose proof (land _ _ H 177142 400 33 (node 2) (node 159325) _ _
    ltac:(vm_compute;reflexivity) R V) as D.
  unfold PtwArray.enabled. rewrite (ReadRoute.bit_value _ _ _ _ D), !andb_true_iff.
  intros [_ [T _]]. exact (allow (proj1 (Z.eqb_eq _ _) T)).
Qed.
End Logic.
Theorem enabled start env snaps j :
  DutTrace.legal start env snaps j ->
  let st:=fst (snaps j) in
  PtwArray.enabled st=true -> PtwValid.ready st PtwValid.inst_c=true.
Proof.
  intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ L) as [a0 [J [K Q]]].
  apply (writing a0 st J).
  - intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h u b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X).
  - destruct (Q _ _ _ Retire.reset_row) as [v [X V]].
    change (0 <= v < 2) in X. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd a0 st 2 = sfind 2 (env j)) in Z0. rewrite V in Z0.
    assert (v=0 \/ v=1) as [-> | ->] by lia; [exists false|exists true];exact Z0.
Qed.
End PtwEnable.
