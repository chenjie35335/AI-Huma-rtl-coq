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
Module PtwStable.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma block k p n a b v i j h m r u l s t :
  located p n a 1 -> located i j b 1 -> located h m r 1 ->
  row_at cells 15 v = Some (assignment k 1 (VExprBinOp VBinLOr (node a) (node b))) ->
  row_at cells 66 u = Some (assignment l 1 (VExprUniOp VUniNot (node k))) ->
  row_at cells (fst s) (snd s) = Some (assignment t 1 (VExprBinOp VBinLAnd (node r) (node l))) ->
  flag st b=true -> B t false.
Proof.
  intros A F R K L T Y.
  pose proof (lor _ _ H _ _ _ _ _ _ _ K (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F)) as D.
  rewrite Y,orb_true_r in D.
  pose proof (invert _ _ H _ _ _ _ _ L D) as G.
  pose proof (land _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ R) G) as C.
  destruct (flag st r); exact C.
Qed.
Lemma retained k p n a t b i j :
  row_at cells p n = Some (assignment k 20 (VExprCond (node a) (tap_expr 20 t) (node b))) ->
  located i j b 20 -> proper 20 t -> B a false -> word st k=word st b.
Proof.
  intros K Y P R.
  destruct (LoadLogic.mux _ _ H _ _ _ _ a _ (node b) _ _ _ K ltac:(lia) R
    (good_tap _ _ H 20 t ltac:(lia) P) (PhysicalPc.get _ _ H _ _ _ _ Y)) as [_ A].
  change (rd d st k = value 20 (word st b)) in A.
  rewrite (read_eq _ _ k (proj1 (lookup _ _ H _ _ _ K))) in A. unfold word at 1. rewrite A. reflexivity.
Qed.
Lemma same : flying st (at_client st)=true ->
  vpn st=stored_v st (owner_i st) /\ root st=stored_r st (owner_i st).
Proof.
  intro F. destruct (PtwOwner.addresses _ _ H U) as [V R]. rewrite V,R.
  unfold at_client in F. destruct (owner_i st).
  - pose proof (block 177428 874 311 271563 271560 260 874 308 391 750 329871 24 177449
      (393%nat,172%nat) 177429 ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F) as T.
    split.
    + exact (retained 177431 400 31 177429 (Tap 329872 122 (Some 100) 391 751) 271567 874 315
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
    + exact (retained 177432 400 32 177429 (Tap 329872 122 (Some 66) 391 751) 271566 874 314
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
  - pose proof (block 177409 874 302 271554 271551 259 874 299 807 235 94047 23 177427
      (807%nat,254%nat) 177410 ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F) as T.
    split.
    + exact (retained 177412 807 403 177410 (Tap 284384 122 (Some 100) 807 378) 271558 874 306
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
    + exact (retained 177413 807 404 177410 (Tap 284384 122 (Some 66) 807 378) 271557 874 305
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor;discriminate) T).
Qed.
End Logic.
Theorem stable start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  state after<>0 -> vpn after=vpn st /\ root after=root st.
Proof.
  intros L st after W. destruct (continuing _ _ _ _ L W) as (En & _ & _ & O).
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (same _ _ H U (invariant _ _ _ _ L W)) as [V R]. rewrite O in V,R.
  unfold after. rewrite V,R. exact (capture_owner _ _ _ _ L En).
Qed.
End PtwStable.
