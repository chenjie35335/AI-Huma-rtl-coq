From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutReadRoute HumaDutNpcNextCond.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue.

From Huma Require Import HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix.

From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutReadTree.
From Huma Require Import HumaDutResult HumaDutResultCheck.
From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld.
From Huma Require Import HumaDutNpcDeepJalIbFire.

Import NpcDeepJalIbFire.

From Huma Require Import HumaDutNpcDeepJalIbLayout.
Import NpcDeepJalIbLayout.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.

From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBSiblings.
Module PipelineAdjacentDecode.
Import NpcDeepJalIbAgeDepth.
Lemma bypass_set d st i:observed d st -> (i<8)%nat -> Z.of_nat i<push st ->
 flag st (id (bpin i))=true.
Proof.
 intros H I X. unfold push in X. destruct (flag st 108053) eqn:Y;[|lia].
 destruct (RobEnqueue.onto (on st) 8 (Z.of_nat i) ltac:(unfold count in X;lia)) as (b&B&V&E).
 pose proof (proj2 (valid _ _ (64+i)%nat H ltac:(lia))) as D.
 unfold valid_pin in D. replace (Nat.ltb (64+i) 64) with false in D by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i in D by lia. apply D. exists b. split;[exact B|].
 unfold live,destination,target,index,count. replace (Nat.ltb (64+i) 64) with false by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i by lia. rewrite (firing _ _ _ H B),Y,V,E. now rewrite Z.eqb_refl.
Qed.
Theorem prefix d st j i: observed d st -> (i<=j<8)%nat ->
 StqFastTypeQBOrigin.accepted st j -> StqFastTypeQBOrigin.accepted st i.
Proof.
 intros H J (T&F&M&K). refine (conj T (conj F (conj M _))).
 pose proof (StqFastTypeQBSiblings.older H j i J (StqFastTypeQBPack.available H _ (proj2 J) K)) as W.
 pose proof (room d st H j (proj2 J) K) as X.
 assert (I:(i<8)%nat) by lia.
 destruct (pins _ I) as (C&_&D). destruct (StqFastTypeQBPack.links _ I) as [E [N A]].
 destruct (StqFastTypeQBPrefix.muxes _ I) as [Z _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ N (tap_bit _ _ H _ _ _ Z)) as V.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ E) V) as B.
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ _ _ D
  (tap_bit _ _ H 127735 13 412 ltac:(vm_compute;auto))
  (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H _ _ _ C))
  (ReadTree.good_bit _ _ _ _ (below _ _ H i I))) as S.
 unfold StqFastTypeQBPack.lane. rewrite (ReadRoute.bit_value _ _ _ _ B),andb_true_iff,(ReadRoute.bit_value _ _ _ _ S).

 split;[|unfold StqFastTypeQBPrefix.drop in W;now rewrite W].
 unfold real,NpcDeepJalIbQueue.bypass in X.
 destruct (flag st 127735);[exact (bypass_set _ _ _ H I ltac:(lia))|apply Z.gtb_lt;lia].
Qed.
End PipelineAdjacentDecode.
