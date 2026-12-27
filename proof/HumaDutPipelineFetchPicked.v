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
Module PipelineFetchPicked.
Import PtwControl.
Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected : picked st itlb=start_walk st && choice st.
Proof.
  assert (V:good d st 2 (node 177460) (if choice st then 2 else 1)).
  { split;[destruct (choice st);lia|].
    apply (compute d st H 177460 2 807 356
      (VExprBinOp VBinShl (RV.cast 2 (RV.lit 1 1)) (VExprBinOp VBinMul (node 177459) (RV.num 1)))
      _ ltac:(vm_compute;reflexivity)).
    pose proof (tap_bit _ _ H 177459 807 336 ltac:(vm_compute;auto)) as O.
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in O.
    rewrite O. unfold choice. destruct (flag st 177459);reflexivity. }
  destruct (LoadLogic.mux d st H 328504 807 399 2 177458 (node 177460) (RV.lit 2 0)
    (start_walk st) _ 0 ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177458 807 377 ltac:(vm_compute;auto)) V
    ltac:(split;[lia|reflexivity])) as [_ M].
  unfold ev,node in M;cbn [evalExpr] in M;fold (rd d st) in M.
  rewrite (proj1 (typed _ _ H 807 399 328504 2 ltac:(vm_compute;auto))) in M.
  unfold picked,word. rewrite M.
  destruct (start_walk st),(choice st);reflexivity.
Qed.
Lemma request k n a b:
 row_at cells 807 n=Some (assignment k 1
    (VExprBinOp VBinShr (join 2 1 (node 177430) (node 177411))
      (VExprBinOp VBinMul (node a) (RV.num 1)))) ->
 PhysicalGuard.read d st a b ->
 PhysicalGuard.read d st k (if b then flag st 177430 else flag st 177411).
Proof.
 intros T O. apply (compute _ _ H _ _ _ _ _ _ T).
 pose proof (tap_bit _ _ H 177430 400 30 ltac:(vm_compute;auto)) as I.
 pose proof (tap_bit _ _ H 177411 807 275 ltac:(vm_compute;auto)) as D.
 unfold ev,RV.resize,join,RV.cast,node. cbn [evalExpr].
 unfold PhysicalGuard.read in O,I,D. rewrite O,I,D.
 destruct b,(flag st 177430),(flag st 177411);reflexivity.
Qed.
Theorem pick : picked st itlb=true -> flag st 177430=true.
Proof.
 pose proof (tap_bit _ _ H 271572 874 320 ltac:(vm_compute;auto)) as O.
 pose proof (invert _ _ H 177451 15 262 (node 271572) _ ltac:(vm_compute;reflexivity) O) as N.
 pose proof (request 177453 295 271572 _ ltac:(vm_compute;reflexivity) O) as F.
 pose proof (request 177456 296 177451 _ ltac:(vm_compute;reflexivity) N) as G.
 pose proof (invert _ _ H 177454 807 317 (node 177453) _ ltac:(vm_compute;reflexivity) F) as X.
 pose proof (PtwControl.idle d st H) as I.
 pose proof (land _ _ H 177452 807 316 (node 177450) (node 177453) _ _
    ltac:(vm_compute;reflexivity) I F) as A.
 pose proof (land _ _ H 177455 807 337 (node 177450) (node 177454) _ _
    ltac:(vm_compute;reflexivity) I X) as B.
 pose proof (land _ _ H 177457 807 358 (node 177455) (node 177456) _ _
    ltac:(vm_compute;reflexivity) B G) as C.
 pose proof (lor _ _ H 177458 807 377 (node 177452) (node 177457) _ _
    ltac:(vm_compute;reflexivity) A C) as T.
 pose proof (ReadRoute.logic_mux _ _ H 177459 807 336 177452 271572 177451 _ _ _
    ltac:(vm_compute;reflexivity) A O N) as M.
 rewrite selected. unfold start_walk,choice.
 rewrite (ReadRoute.bit_value _ _ _ _ T),(ReadRoute.bit_value _ _ _ _ M).
 destruct (state st=?0),(flag st 271572),(flag st 177430),(flag st 177411);reflexivity || discriminate.
Qed.
End Step.
End PipelineFetchPicked.
