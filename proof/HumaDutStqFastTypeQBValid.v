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
Module StqFastTypeQBValid.
Import Frame NativeStore Bus LoadLogic ReadZero ResetOffers ResetRename RobTally StateNextOnce.
Definition valid st i:=Z.testbit (word st 256533) (Z.of_nat i).
Lemma left_bit d st i : observed d st -> (i<8)%nat ->
 ev d st (sel 256533 (Z.of_nat i)) = value 1 (Z.b2z (valid st i)).
Proof.
 intros H I. assert (P:proper 1 (Tap 256533 8 (Some (Z.of_nat i)) 863 451)).
  { split;[vm_compute;auto|cbn [offset size];lia]. }
  destruct (good_tap d st H 1 _ ltac:(lia) P) as [R T].
  change (0<=bitSlice (word st 256533) (Z.of_nat i) (Z.of_nat i+1)<2) in R.
  unfold valid. rewrite <- Reclaim.extract by lia.
  assert (X:Z.b2z (bitSlice (word st 256533) (Z.of_nat i) (Z.of_nat i+1) =? 1) =
    bitSlice (word st 256533) (Z.of_nat i) (Z.of_nat i+1)).
  { destruct (Z.eq_dec (bitSlice (word st 256533) (Z.of_nat i) (Z.of_nat i+1)) 1) as [->|N]; [reflexivity|].
    replace (bitSlice (word st 256533) (Z.of_nat i) (Z.of_nat i+1)) with 0 by lia. reflexivity. }
  rewrite X. exact T.
Qed.
Lemma clear d st i l b :observed d st -> (i<8)%nat ->
 nth_error rows (7-i)=Some l -> bitpos l=Z.of_nat i ->
 PhysicalGuard.read d st 2 b -> MatchDecodeBus.take_rename st=true ->
 valid st i=false -> flag st (id (final l))=false.
Proof.
 intros H I InL Bit R Hold Empty.
 pose proof (proj1 (forallb_forall _ _) checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L M] A] B] U] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok mask cells) as C.
 pose proof (wire_ok _ C _ _ U) as UL. rewrite Bit in UL.
 pose proof (tap_bit d st H _ _ _ (NpcNextCache.width_ok _ C _ _ A)) as J.
 assert (Q:rd d st (id (left_out l))=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ UL).
   pose proof (left_bit _ _ _ H I) as K. rewrite Empty in K.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in K. rewrite K.
   unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in J. rewrite J.
   destruct (flag _ _);reflexivity. }
 pose proof (wire_ok _ C _ _ V) as VR.
 pose proof (tap_bit _ _ H (id (right_out l)) (page (right_out l)) (idx (right_out l))
  ltac:(unfold located;rewrite VR;split;reflexivity)) as Y.
 pose proof (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto)) as D.
 unfold MatchDecodeBus.take_rename in Hold. rewrite Hold in D.
 assert (G:PhysicalGuard.read d st (mux l) false).
 { apply (compute _ _ H _ _ _ _ _ _ (wire_ok _ C _ _ T)).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in Y,D. unfold rd in Q. rewrite Y,D,Q. reflexivity. }
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (wire_ok _ C _ _ S)
   (tap_bit d st H 7227 295 59 ltac:(vm_compute;auto)) G) as Gate.
 rewrite andb_false_r in Gate.
 apply (ReadRoute.bit_value d st). destruct b;exact (RobHead.g d st H _ _ _ _ _ _ _ 0
   (wire_ok _ C _ _ Z) ltac:(lia) R ltac:(lia) ltac:(lia) Gate).
Qed.

Lemma offered_before start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat -> offer (fst (s (S j))) i=true ->
 MatchDecodeBus.powered (env j)=true /\
 (if MatchDecodeBus.take_rename (fst (s j)) then valid (fst (s j)) i else offer (fst (s j)) i)=true.
Proof.
 intros L I T. pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (RobCapacity.reset_value _ _ _ _ J) as [b R].
 destruct b.
 2:{ unfold offer,RobSpan.fire in T. rewrite (ResetDispatch.reset_offers _ _ _ _ L R),Z.bits_0 in T. discriminate. }
 split.
 - unfold MatchDecodeBus.powered,flag,word. destruct R as [_ R]. change (sfind 2 (env j)=value 1 1) in R. rewrite R. reflexivity.
 - destruct (MatchDecodeBus.take_rename _) eqn:M.
   + destruct (valid _ _) eqn:V;[reflexivity|].
     destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. rewrite (capture _ _ _ H U _ I) in T.
     destruct (links i I) as [P [Q E]].
     destruct (DutInput.at_edge _ _ _ _ J) as [f [G [A _]]].
     rewrite (clear _ _ _ _ true G I P Q (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)) M V) in T. discriminate.
   + destruct (offer (fst (s j)) i) eqn:V;[reflexivity|].
     rewrite (StateNextUnique.held _ _ _ _ _ L I M (or_introl V)) in T. discriminate.
Qed.
End StqFastTypeQBValid.
