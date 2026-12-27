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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutPack HumaDutExLoadMaskCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobDoneHead
 HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneSpan HumaDutResetOffers HumaDutMatchDecodeBus
 HumaDutStateNextSource HumaDutWbRobEnqueue HumaDutWbRobRetained.
Module StateNextOnce.
Import Frame NativeStore Bus LoadLogic ReadZero ResetOffers ResetRename ResetDispatch RobTally.
Definition atlane i:=nth (7-i) rows (hd (Lane 0 (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)
 0 0 0 0 (L 0 0 0)) rows).
Lemma links i: (i<8)%nat ->
 nth_error rows (7-i)=Some (atlane i) /\ bitpos (atlane i)=Z.of_nat i /\
 drives (rp (atlane i)) 1 (VExprUniOp VUniNot (node (nth i send 0))).
Proof. do 8 (destruct i;[intros;vm_compute;auto|]);lia. Qed.
Definition lane_bit st l := Z.b2z (flag st (id (final l))).
Lemma capture d st next: observed d st -> DutEdge.updates d st next ->
 forall i,(i<8)%nat -> offer next i=flag st (id (final (atlane i))).
Proof.
 intros H U i I.
 assert (F:forall l,In l rows -> Pack.packed d st 1 1 (node (id (final l))) [lane_bit st l]).
 { intros l T. pose proof (proj1 (forallb_forall _ _) checked _ T) as X.
   unfold verify in X. apply andb_true_iff in X as [_ X].
   pose proof (wire_ok _ (NpcNextCache.cache_ok mask cells) _ _ X) as E.
   apply Pack.leaf;[lia|unfold lane_bit;destruct (flag _ _);cbn;lia|].
   exact (tap_bit _ _ H _ _ _ ltac:(unfold located;rewrite E;split;reflexivity)). }
 assert (A:Pack.packed d st 1 8 offers (map (lane_bit st) rows)).
 {
   pose proof (F (atlane 0) (nth_error_In _ _ (proj1 (links 0%nat ltac:(lia))))) as X0.
   pose proof (F (atlane 1) (nth_error_In _ _ (proj1 (links 1%nat ltac:(lia))))) as X1.
   pose proof (F (atlane 2) (nth_error_In _ _ (proj1 (links 2%nat ltac:(lia))))) as X2.
   pose proof (F (atlane 3) (nth_error_In _ _ (proj1 (links 3%nat ltac:(lia))))) as X3.
   pose proof (F (atlane 4) (nth_error_In _ _ (proj1 (links 4%nat ltac:(lia))))) as X4.
   pose proof (F (atlane 5) (nth_error_In _ _ (proj1 (links 5%nat ltac:(lia))))) as X5.
   pose proof (F (atlane 6) (nth_error_In _ _ (proj1 (links 6%nat ltac:(lia))))) as X6.
   pose proof (F (atlane 7) (nth_error_In _ _ (proj1 (links 7%nat ltac:(lia))))) as X7.
   exact (Pack.branch _ _ _ 4 _ _ _ _ ltac:(lia) (Pack.branch _ _ _ 2 _ _ _ _ ltac:(lia) (Pack.branch _ _ _ 1 _ _ _ _ ltac:(lia) X7 X6) (Pack.branch _ _ _ 1 _ _ _ _ ltac:(lia) X5 X4)) (Pack.branch _ _ _ 2 _ _ _ _ ltac:(lia) (Pack.branch _ _ _ 1 _ _ _ _ ltac:(lia) X3 X2) (Pack.branch _ _ _ 1 _ _ _ _ ltac:(lia) X1 X0))). }
 destruct A as (_ & _ & z & E & T).
 assert (Row:row_at cells 848 1138=Some (RV.Eqn 235779 8 true None (RV.resize 8 offers))) by (vm_compute;reflexivity).
 pose proof (U _ _ _ Row eq_refl eq_refl _ (ExLoadMask.truncate _ _ 8 _ _ ltac:(lia) E)) as Y.
 cbn [RV.lhs] in Y. unfold offer,RobSpan.fire;unfold word at 1. rewrite Y.
 change (Z.testbit (z mod 2^8) (Z.of_nat i)=flag st (id (final (atlane i)))).
 rewrite Z.mod_pow2_bits_low by lia.
 specialize (T (7-i)%nat (lane_bit st (atlane i)) ltac:(rewrite nth_error_map,(proj1 (links i I));reflexivity)).
 pose proof (proj2 T 0 ltac:(lia)) as W. replace (0+8-(Z.of_nat (7-i)+1)*1) with (Z.of_nat i) in W by lia.
 rewrite W. unfold lane_bit. destruct (flag _ _);reflexivity.
Qed.
End StateNextOnce.
