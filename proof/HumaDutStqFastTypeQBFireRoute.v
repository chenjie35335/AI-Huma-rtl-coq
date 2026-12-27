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
From Huma Require Import HumaDutStateNextOnce.
From Huma Require Import HumaDutReclaim HumaDutStateNextUnique.
From Huma Require Import HumaDutStqFastTypeQBValid HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBOrigin HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBSiblings HumaDutRobDoneOffers HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBSpan HumaDutPc HumaDutStateNextOnehot HumaDutStateNextBalance HumaDutMatchFtqLogic HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStqFastTypeQBBlocked .
Module StqFastTypeQBFireRoute.
Import Frame NativeStore Bus LoadLogic ReadZero ResetOffers ResetRename RobTally StateNextOnce
 StqFastTypeQBValid StqFastTypeQBBlocked.
Definition go i:=nth i [(ReadZero.L 176958 525 272);(ReadZero.L 177001 525 274);(ReadZero.L 177042 525 276);(ReadZero.L 177077 525 278);(ReadZero.L 177106 525 280);(ReadZero.L 177141 525 282);(ReadZero.L 177155 525 284);(ReadZero.L 177164 525 286)] (ReadZero.L 0 0 0).
Lemma pins i : (i<8)%nat ->
 drives (lp (atlane i)) 1 (VExprUniOp VUniNeg (RV.resize 1 (sel 176929 (Z.of_nat i)))) /\
 drives (go i) 1 (VExprBinOp VBinBAnd (op (left_out (atlane i))) (node 223849)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Definition permit st i:=valid st i && negb (blocked st i).
Definition sent st i:=permit st i && MatchDecodeBus.take_rename st.
Section Circuit.
Context {d st} (H:observed d st).
Lemma low i : (i<8)%nat ->
 ev d st (sel 176929 (Z.of_nat i)) = value 1 (Z.b2z (blocked st i)).
Proof.

 intro I. assert (P:proper 1 (Tap 176929 8 (Some (Z.of_nat i)) 521 278)).
  { split;[vm_compute;auto|cbn [offset size];lia]. }
  destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
  change (0<=bitSlice (word st 176929) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
  unfold blocked. rewrite <- Reclaim.extract by lia.
  assert (X:Z.b2z (bitSlice (word st 176929) (Z.of_nat i) (Z.of_nat i+1) =? 1) =
    bitSlice (word st 176929) (Z.of_nat i) (Z.of_nat i+1)).
  { destruct (Z.eq_dec (bitSlice (word st 176929) (Z.of_nat i) (Z.of_nat i+1)) 1) as [->|N]; [reflexivity|].
    replace (bitSlice (word st 176929) (Z.of_nat i) (Z.of_nat i+1)) with 0 by lia. reflexivity. }
  rewrite X. exact T.
Qed.
Lemma left i : (i<8)%nat ->
 PhysicalGuard.read d st (id (left_out (atlane i))) (permit st i).
Proof.
 intro I. destruct (StateNextOnce.links _ I) as [InL [Bit _]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L M] A] B] U] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as C.
 pose proof (wire_ok _ C _ _ U) as UL. rewrite Bit in UL.
 assert (J:PhysicalGuard.read d st (id (lp (atlane i))) (negb (blocked st i))).
 { apply (compute _ _ H _ _ _ _ _ _ (proj1 (pins _ I))).
   pose proof (low i I) as Y. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Y. rewrite Y.
   destruct (blocked _ _);reflexivity. }
 apply (compute _ _ H _ _ _ _ _ _ UL).
 pose proof (left_bit _ _ _ H I) as K. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in K. rewrite K.
 unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in J. rewrite J.
 unfold permit. destruct (valid st i),(blocked st i);reflexivity.
Qed.
Lemma launched i : (i<8)%nat -> PhysicalGuard.read d st (id (go i)) (sent st i).
Proof.
 intro I. exact (gate_and _ _ H _ _ _ _ _ _ _ (proj2 (pins _ I)) (left i I)
  (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto))).
Qed.
Lemma denied i : (i<8)%nat -> PhysicalGuard.read d st 2 true -> MatchDecodeBus.take_rename st=true ->
 permit st i=false -> flag st (id (final (atlane i)))=false.
Proof.
 intros I R Hold Empty. destruct (StateNextOnce.links _ I) as [InL [Bit _]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L M] A] B] U] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as C.
 pose proof (left _ I) as Q. rewrite Empty in Q. unfold PhysicalGuard.read in Q.
 pose proof (wire_ok _ C _ _ V) as VR.
 pose proof (tap_bit _ _ H (id (right_out (atlane i))) (page (right_out (atlane i))) (idx (right_out (atlane i)))
  ltac:(unfold located;rewrite VR;split;reflexivity)) as Y.
 pose proof (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto)) as D.
 unfold MatchDecodeBus.take_rename in Hold. rewrite Hold in D.
 assert (G:PhysicalGuard.read d st (mux (atlane i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ (wire_ok _ C _ _ T)).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in Y,D. unfold rd in Q. rewrite Y,D,Q. reflexivity. }
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (wire_ok _ C _ _ S)
   (tap_bit d st H 7227 295 59 ltac:(vm_compute;auto)) G) as Gate.
 rewrite andb_false_r in Gate.
 apply (ReadRoute.bit_value d st). exact (RobHead.g d st H _ _ _ _ _ _ _ 0
   (wire_ok _ C _ _ Z) ltac:(lia) R ltac:(lia) ltac:(lia) Gate).
Qed.
End Circuit.
Lemma fresh start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat -> offer (fst (s (S j))) i=true ->
 MatchDecodeBus.take_rename (fst (s j))=true -> permit (fst (s j)) i=true.
Proof.
 intros L I V D. pose proof (proj1 (offered_before _ _ _ _ _ L I V)) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. rewrite (StateNextOnce.capture _ _ _ H U _ I) in V.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [B R]]. rewrite P in R.
 destruct (permit _ _) eqn:A;[reflexivity|]. rewrite (denied B _ I R D A) in V. discriminate V.
Qed.
End StqFastTypeQBFireRoute.
