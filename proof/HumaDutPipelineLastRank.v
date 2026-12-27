From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Select ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.

From Huma Require Import HumaDutStore HumaDutReadRoute HumaDutGuard HumaDutPtwNextPacket HumaDutNpcDeepJalIbEntry.
Import NativeStore.
Module PipelineLastRank.
Import NpcDeepJalIbRank NpcDeepJalIqKeep.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma cell i : (i<8)%nat -> good d st 1 (node (lane (Z.of_nat i))) (Z.b2z (on st i)).
Proof. intro I. split;[destruct (on st i);cbn;lia|exact (valid_cell _ _ _ H I)]. Qed.
Lemma top i k l p q e x :
 (i<8)%nat -> good d st 8 e x ->
 drives (L k 348 p) 1 (VExprUniOp VUniNot e) ->
 drives (L l 351 q) 1 (la (node (lane (Z.of_nat i))) (node k)) ->
 flag st l=true -> x=0.
Proof.
 intros I [X E] D F A.
 assert (K:PhysicalGuard.read d st k (x=?0)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^8)=?0) mod 2) mod 2) 1)=value 1 (Z.b2z (x=?0))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity. }
 pose proof (ReadRoute.bit_value _ _ _ _ (logical d st H _ _ _ (on st i) (x=?0) F (proj2 (cell _ I)) K)) as Z.
 change (flag st l=(on st i && (x=?0))) in Z. rewrite A in Z. symmetry in Z. apply andb_true_iff in Z. exact (proj1 (Z.eqb_eq _ _) (proj2 Z)).
Qed.
Lemma rank i:(i<8)%nat -> on st i=true -> flag st (NpcDeepJalIbEntry.last (Z.of_nat i))=true ->
 count st 8=count st i+1.
Proof.
 intros I A Y.
 assert (B:forall i,(i<8)%nat -> 0<=Z.b2z (on st i)) by (intros u _;destruct (on st u);cbn;lia).
 pose proof (B 1%nat ltac:(lia)) as H1.
 pose proof (B 2%nat ltac:(lia)) as H2.
 pose proof (B 3%nat ltac:(lia)) as H3.
 pose proof (B 4%nat ltac:(lia)) as H4.
 pose proof (B 5%nat ltac:(lia)) as H5.
 pose proof (B 6%nat ltac:(lia)) as H6.
 pose proof (B 7%nat ltac:(lia)) as H7.
 destruct i as [|i].
 { pose proof (top 0%nat 108197 108203 14%nat 12%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (cell 6%nat ltac:(lia))) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 5%nat ltac:(lia)) (cell 4%nat ltac:(lia)))) (PtwPacket.concat d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 3%nat ltac:(lia)) (cell 2%nat ltac:(lia))) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 1%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 1 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 1 0)=value 1 0)))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 1%nat 108304 108309 15%nat 13%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 3 5 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 6%nat ltac:(lia)) (cell 5%nat ltac:(lia)))) (PtwPacket.concat d st 2 3 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 4%nat ltac:(lia)) (cell 3%nat ltac:(lia))) (PtwPacket.concat d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) (cell 2%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 2 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 2 0)=value 2 0)))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 2%nat 108407 108412 16%nat 14%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 2 6 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (cell 6%nat ltac:(lia))) (PtwPacket.concat d st 2 4 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 5%nat ltac:(lia)) (cell 4%nat ltac:(lia))) (PtwPacket.concat d st 1 3 _ _ _ _ ltac:(lia) ltac:(lia) (cell 3%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 3 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 3 0)=value 3 0)))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 3%nat 108511 108517 17%nat 15%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 1 7 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (PtwPacket.concat d st 2 5 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 6%nat ltac:(lia)) (cell 5%nat ltac:(lia))) (PtwPacket.concat d st 1 4 _ _ _ _ ltac:(lia) ltac:(lia) (cell 4%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 4 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 4 0)=value 4 0)))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 4%nat 108615 108621 18%nat 16%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 2 6 _ _ _ _ ltac:(lia) ltac:(lia) (PtwPacket.concat d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (cell 6%nat ltac:(lia))) (PtwPacket.concat d st 1 5 _ _ _ _ ltac:(lia) ltac:(lia) (cell 5%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 5 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 5 0)=value 5 0))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 5%nat 108720 108726 19%nat 17%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 1 7 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (PtwPacket.concat d st 1 6 _ _ _ _ ltac:(lia) ltac:(lia) (cell 6%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 6 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 6 0)=value 6 0))))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 destruct i as [|i].
 { pose proof (top 6%nat 108824 108830 20%nat 18%nat _ _ ltac:(lia)
   (PtwPacket.concat d st 1 7 _ _ _ _ ltac:(lia) ltac:(lia) (cell 7%nat ltac:(lia)) (conj (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 7 ltac:(lia) ltac:(lia))) (eq_refl : ev d st (RV.lit 7 0)=value 7 0)))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Y) as X.
   unfold count. cbn [RobTally.tally]. rewrite A. cbn [Z.b2z] in X |- *. lia. }
 assert (i=0%nat) by lia. subst. unfold count. cbn [RobTally.tally]. rewrite A. reflexivity.
Qed.
End Gates.
End PipelineLastRank.
