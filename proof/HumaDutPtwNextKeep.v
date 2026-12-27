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
Module PtwKeep.
Definition cust (b:bool) := if b then PtwValid.inst_c else PtwValid.data_c.
Lemma connection b : PtwValid.lane (cust b)=client_of b /\ PtwValid.client_ok (cust b).
Proof. destruct b;split;try reflexivity;[exact (proj2 PtwValid.checked)|exact (proj1 PtwValid.checked)]. Qed.
Lemma no_request d st b : observed d st -> released st (client_of b)=false ->
  flag st (id (PtwValid.req (cust b)))=false.
Proof.
  intros H F. destruct (connection b) as [E (_ & _ & R & C & G & _)].
  pose proof (ReadRoute.bit_value _ _ _ _ (lor _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ R) (tap_bit _ _ H _ _ _ C))) as T.
  rewrite E in T. unfold released in F. rewrite F in T. symmetry in T. exact (proj1 (proj1 (orb_false_iff _ _) T)).
Qed.
Lemma held d st b : observed d st -> released st (client_of b)=false ->
  word st (id (src (vreg b))) = stored_v st b /\ word st (id (src (rreg b))) = stored_r st b.
Proof.
  intros H F. pose proof (no_request _ _ _ H F) as N. destruct b.
  - pose proof (tap_bit _ _ H 329871 391 750 ltac:(vm_compute;auto)) as R.
    change (flag st 329871=false) in N. rewrite N in R.
    pose proof (land _ _ H 177429 393 172 (node 329871) (node 177449) _ _
      ltac:(vm_compute;reflexivity) R (tap_bit _ _ H 177449 66 24 ltac:(vm_compute;auto))) as T.
    split.
    + exact (PtwStable.retained _ _ H 177431 400 31 177429 (Tap 329872 122 (Some 100) 391 751) 271567 874 315
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
    + exact (PtwStable.retained _ _ H 177432 400 32 177429 (Tap 329872 122 (Some 66) 391 751) 271566 874 314
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
  - pose proof (tap_bit _ _ H 94047 807 235 ltac:(vm_compute;auto)) as R.
    change (flag st 94047=false) in N. rewrite N in R.
    pose proof (land _ _ H 177410 807 254 (node 94047) (node 177427) _ _
      ltac:(vm_compute;reflexivity) R (tap_bit _ _ H 177427 66 23 ltac:(vm_compute;auto))) as T.
    split.
    + exact (PtwStable.retained _ _ H 177412 807 403 177410 (Tap 284384 122 (Some 100) 807 378) 271558 874 306
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
    + exact (PtwStable.retained _ _ H 177413 807 404 177410 (Tap 284384 122 (Some 66) 807 378) 271557 874 305
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
Qed.
Lemma keep_tags start env snaps j b :
  DutTrace.legal start env snaps (S j) -> flag (env j) reset_n_id=true ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  released st (client_of b)=false ->
  stored_v after b=stored_v st b /\ stored_r after b=stored_r st b.
Proof.
  intros L En st after F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  unfold stored_v,stored_r,after.
  rewrite (write_bank _ _ _ _ _ L (proj1 (cert b))), (write_bank _ _ _ _ _ L (proj2 (cert b))), En.
  exact (held _ _ _ H F).
Qed.
End PtwKeep.
