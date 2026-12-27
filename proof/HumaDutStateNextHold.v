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
Module StateNextHold.
Import Frame NativeStore Bus LoadLogic ReadZero ResetOffers ResetRename RobTally StateNextOnce.
Lemma send_bit d st i:observed d st -> (i<8)%nat ->
 PhysicalGuard.read d st (nth i send 0) (flag st (nth i send 0)).
Proof.
 intros H I. apply (tap_bit _ _ H _ (nth i [436;453;455;455;455;455;455;455]%nat 0%nat)
   (nth i [949;8;297;298;299;300;301;302]%nat 0%nat)).
 do 8 (destruct i;[vm_compute;auto|]);lia.
Qed.
Lemma clear d st i l b :observed d st -> (i<8)%nat ->
 nth_error rows (7-i)=Some l -> bitpos l=Z.of_nat i ->
 drives (rp l) 1 (VExprUniOp VUniNot (node (nth i send 0))) ->
 PhysicalGuard.read d st 2 b -> MatchDecodeBus.take_rename st=false ->
 (offer st i=false \/ take st i=true) -> flag st (id (final l))=false.
Proof.
 intros H I InL Bit Neg R Hold Empty.
 pose proof (proj1 (forallb_forall _ _) checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L M] A] B] U] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok mask cells) as C.
 pose proof (wire_ok _ C _ _ V) as VR. rewrite Bit in VR.
 pose proof (send_bit _ _ _ H I) as SE.
 assert (J:PhysicalGuard.read d st (id (rp l)) (negb (flag st (nth i send 0)))).
 { apply (compute _ _ H _ _ _ _ _ _ Neg).
   unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in SE. rewrite SE.
   destruct (flag _ _);reflexivity. }
 assert (Q:rd d st (id (right_out l))=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ VR).
   pose proof (offered _ _ H _ I) as K. change (ev d st (sel 235779 (Z.of_nat i))=value 1 (Z.b2z (offer st i))) in K.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in K. rewrite K.
   unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in J. rewrite J.
   destruct Empty as [E|E].
   - rewrite E. destruct (flag _ _);reflexivity.
   - apply andb_true_iff in E as [E _]. rewrite E. destruct (offer _ _);reflexivity. }
 pose proof (wire_ok _ C _ _ U) as UL.
 pose proof (tap_bit _ _ H (id (left_out l)) (page (left_out l)) (idx (left_out l))
  ltac:(unfold located;rewrite UL;split;reflexivity)) as Y.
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
End StateNextHold.
