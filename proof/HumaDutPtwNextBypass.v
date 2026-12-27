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
From Huma Require Import HumaDutPtwNextDirect.
From Huma Require Import HumaDutPtwNextReady.
Module PtwBypass.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Lemma reply : F 329870=true -> F 271565=true.
Proof.
  intro A0.
  destruct (PtwDirect.miss _ _ H 329870 391 749 160081 329860 360 596 389 153
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A0) as [N160081 A1].
  pose proof (PtwDirect.skip _ _ H U 329860 389 153 160081 381579 329859 983 360 596 387 269
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A1) as A2.
  destruct (PtwDirect.miss _ _ H 329859 387 269 160082 329842 360 597 385 2
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A2) as [N160082 A3].
  pose proof (PtwDirect.skip _ _ H U 329842 385 2 160081 381569 329841 973 360 596 383 840
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A3) as A4.
  pose proof (PtwDirect.skip _ _ H U 329841 383 840 160082 381568 329840 972 360 597 381 662
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160082 A4) as A5.
  destruct (PtwDirect.miss _ _ H 329840 381 662 160083 329722 360 598 380 515
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A5) as [N160083 A6].
  pose proof (PtwDirect.skip _ _ H U 329722 380 515 160081 381488 329721 892 360 596 378 365
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160081 A6) as A7.
  pose proof (PtwDirect.skip _ _ H U 329721 378 365 160082 381487 329720 891 360 597 365 297
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160082 A7) as A8.
  pose proof (PtwDirect.skip _ _ H U 329720 365 297 160083 381486 329719 890 360 598 361 1
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) N160083 A8) as A9.
  pose proof (ReadTree.select_bit _ _ H 329719 361 1 160114 (node 330094) (RV.lit 1 0)
    _ _ false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 330094 156 333 ltac:(vm_compute;auto)))
    ltac:(split;[cbn;lia|reflexivity])) as V.
  rewrite (ReadRoute.bit_value _ _ _ _ V) in A9. destruct (F 160114);[|discriminate].
  exact (PtwReady.raw_reply d st H U A9).
Qed.
Lemma valid : F 177152=true -> PtwValid.ready st PtwValid.inst_c=true.
Proof.
  pose proof (lor _ _ H 177152 393 171 (node 160006) (node 329870) _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto))
    (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as T.
  rewrite (ReadRoute.bit_value _ _ _ _ T),orb_true_iff.
  intros [C|C];[exact (PtwDirect.valid_request _ _ H C)|exact (reply C)].
Qed.
End Logic.
Theorem lookup start env snaps k :
  DutTrace.legal start env snaps k ->
  let st:=fst (snaps k) in
  PtwDirect.bypassed st=true ->
  PtwValid.ready st PtwValid.inst_c=true /\ word st 329497=PtwAligned.packet st true.
Proof.
  intros L st T. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  exact (conj (valid _ _ H U (proj2 (proj1 (andb_true_iff _ _) T))) (PtwDirect.direct _ _ H U T)).
Qed.
End PtwBypass.
