From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextMux HumaDutStateNextArray HumaDutStateNextWindow HumaDutStateNextDepth.
From Huma Require Import HumaDutResetOffers HumaDutResetDispatch HumaDutResetRename HumaDutArbBus HumaDutNpcNextCache HumaDutRobDoneOffers HumaDutRobDoneSpan HumaDutRobDoneTally HumaDutCsrIrq.
Module CsrPathFreeOffer.
Import StateNextGrant ResetOffers ArbBus.
Definition item i:=nth i (rev ResetOffers.rows) (Lane 0 none none none none 0 0 0 0 none).
Definition post i:=final (item i).
Definition tap i:= Tap (id (post i)) 1 None (ReadZero.page (post i)) (idx (post i)).
Definition lane i:= Wire 1 (tap i).
Definition pair k:=Cat (lane (S k)) (lane k).
Definition four k:=Cat (pair (S(S k))) (pair k).
Definition mask8:=Cat (four 4%nat) (four O).
Lemma layout: valid mask8.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma row i:(i<8)%nat ->
 bitpos (item i)=Z.of_nat i /\ In (item i) ResetOffers.rows /\
 field mask8 (Z.of_nat i) 1=Some (Some (tap i)).
Proof.
 intro I. split;[do 8 (destruct i;[reflexivity|]);lia|]. split.
 - apply in_rev. apply nth_In. exact I.
 - do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma loaded init env s t i :
 DutTrace.legal init env s (S t) -> (i<8)%nat ->
 RobTally.offer (fst(s(S t))) i=flag (fst(s t)) (id (post i)).
Proof.
 intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (E:row_at cells 848 1138=Some (RV.Eqn 235779 8 true None (RV.resize 8 (expr mask8)))) by (vm_compute;reflexivity).
 destruct (evaluate _ _ _ H layout) as [A B].
 change (0<=val (fst(s t)) mask8<2^8) in A.
 pose proof (U _ _ _ E eq_refl eq_refl _ (Pack.resize_same d _ 8 _ _ ltac:(lia) A B)) as V.
 change (sfind 235779 (fst(s(S t)))=value 8 (val (fst(s t)) mask8)) in V.
 pose proof (slice _ _ _ (Z.of_nat i) 1 _ H layout ltac:(lia) ltac:(lia) ltac:(change (Z.of_nat i+1<=8);lia) (proj2 (proj2 (row _ I)))) as T.
 unfold RobTally.offer,RobSpan.fire,flag. rewrite <-Reclaim.extract by lia.
 assert (W:word (fst(s(S t))) 235779=val (fst(s t)) mask8) by (unfold word;now rewrite V).
 rewrite W. unfold StqWrite.cut in T. now rewrite T.
Qed.
Definition active st i:=Z.testbit (word st 256533) (Z.of_nat i).
Lemma as_good d st k b : PhysicalGuard.read d st k b -> good d st 1 (node k) (Z.b2z b).
Proof. intro X. split;[destruct b;cbn;lia|exact X]. Qed.
Lemma index d st i: observed d st -> (i<8)%nat ->
 ev d st (ResetRename.sel 256533 (Z.of_nat i))=value 1 (Z.b2z (active st i)).
Proof.
 intros H I.
 destruct (good_tap d st H 1 (Tap 256533 8 (Some (Z.of_nat i)) 863 451) ltac:(lia)
  ltac:(split;[vm_compute;auto|cbn [offset size];lia])) as [B X].
 unfold active. rewrite <-Reclaim.extract by lia.
 change (ev d st (tap_expr 1 (Tap 256533 8 (Some (Z.of_nat i)) 863 451))=value 1
   (Z.b2z (Bus.pick st 1 (Tap 256533 8 (Some (Z.of_nat i)) 863 451)=?1))).
 rewrite X. destruct (bool1 _ B) as [b Y]. rewrite Y. destruct b;reflexivity.
Qed.
Lemma spec d st k (x a b:bool) :
 good d st 1 (node k) (if x then Z.b2z a else Z.b2z b) ->
 PhysicalGuard.read d st k (if x then a else b).
Proof. destruct x;intros [_ Y];exact Y. Qed.
Local Opaque NpcNextCache.cache ResetOffers.rows item.
Lemma step init env s t i :
 DutTrace.legal init env s (S t) -> (i<8)%nat ->
 RobTally.offer (fst(s(S t))) i=true ->
 let st:=fst(s t) in
 if MatchDecodeBus.take_rename st
 then active st i=true /\ flag st (id (lp (item i)))=true else RobTally.offer st i=true.
Proof.
 intros L I V st. rewrite (loaded _ _ _ _ _ L I) in V. fold st in V.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H P]]. fold st in H,P.
 destruct (row _ I) as [J [M _]].
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ M) as G.
 unfold ResetOffers.verify in G. rewrite !andb_true_iff in G.
 destruct G as ((((((((_&_) & L0) & R0) & E0) & E1) & E2) & E3) & E4).
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as C.
 pose proof (wire_ok _ C _ _ E0) as U0. rewrite J in U0.
 pose proof (wire_ok _ C _ _ E1) as U1. rewrite J in U1.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ (active st i) _ U0 (index _ _ _ H I)
   (tap_bit d st H _ _ _ (NpcNextCache.width_ok _ C _ _ L0))) as A.
 pose proof (ReadZero.logical _ _ H _ _ _ (RobTally.offer st i) _ U1
   (RobTally.offered _ _ H _ I) (tap_bit d st H _ _ _ (NpcNextCache.width_ok _ C _ _ R0))) as B.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ (wire_ok _ C _ _ E2) ltac:(lia)
    (tap_bit _ _ H 223849 453 15 ltac:(vm_compute;auto)) (as_good _ _ _ _ A) (as_good _ _ _ _ B)) as D.
 pose proof (spec _ _ _ _ _ _ D) as D0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ (wire_ok _ C _ _ E3)
   (tap_bit _ _ H 7227 295 59 ltac:(vm_compute;auto)) D0) as Y.
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H P (wire_ok _ C _ _ E4) ltac:(lia)
   (as_good _ _ _ _ Y)) as X.
 clear - V X.
 unfold flag at 1 in V. unfold post in V. rewrite X in V.
 destruct (MatchDecodeBus.powered _);[|discriminate].
 destruct (flag st 7227);[|discriminate].
 unfold MatchDecodeBus.take_rename.
 destruct (flag st 223849).
 - destruct (active st i),(flag st (id (lp (item i))));try discriminate;auto.
 - destruct (RobTally.offer st i);[reflexivity|discriminate].
Qed.
End CsrPathFreeOffer.
