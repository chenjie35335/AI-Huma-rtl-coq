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
From Huma Require Import HumaDutCsrPathFreeOffer HumaDutStateNextPriority HumaDutStateNextBalance.
Module CsrPathFreeBlock.
Import StateNextPriority CsrPathFreeOffer ResetOffers.
Definition blocked z:=if z=?0 then 0 else 255-(firstbit z-1) mod 256.
Lemma table: forallb (fun z=>forallb (fun i=>
 negb (Z.testbit (Z.of_nat z) (Z.of_nat i)) || Z.testbit (blocked (Z.of_nat z)) (Z.of_nat i)) (seq 0 8)) (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma blocked_bit z i : 0<=z<256 -> (i<8)%nat ->
 Z.testbit (blocked z) (Z.of_nat i)=false -> Z.testbit z (Z.of_nat i)=false.
Proof.
 intros B I F. pose proof (proj1 (forallb_forall _ _) table (Z.to_nat z) ltac:(apply in_seq;lia)) as C.
 pose proof (proj1 (forallb_forall _ _) C i ltac:(apply in_seq;lia)) as T.
 rewrite Z2Nat.id,F,orb_false_r in T by lia. now apply negb_true_iff.
Qed.
Lemma pins i : (i<8)%nat -> drives (lp (item i)) 1
 (VExprUniOp VUniNeg (RV.resize 1 (ResetRename.sel 176929 (Z.of_nat i)))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma invert k p n a z : row_at cells p n=Some (assignment k 8 (VExprUniOp VUniNeg (RV.resize 8 a))) ->
 good d st 8 a z -> good d st 8 (node k) (255-z).
Proof.
 intros T [B Q]. split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
 apply resize_same;[lia|lia|]. pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as U.
 unfold ev in *. cbn [evalExpr]. now rewrite U.
Qed.
Lemma mask z : good d st 8 (node 176859) z -> good d st 8 (node 176929) (blocked z).
Proof.
 intro G. pose proof G as [B Q]. change (0<=z<256) in B.
 pose proof (invert 176875 509 124 (node 176859) _ ltac:(vm_compute;reflexivity) G) as [C R].
 assert (A : ev d st (node 176879) = value 8 (inc z)).
 { apply (compute _ _ H 176879 8 511 163 (VExprBinOp VBinAdd (node 176875) (RV.lit 8 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite R.
   change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
   rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
   change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
   unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
 pose proof (StateNextOnehot.band _ _ H (L 176883 513 236) (node 176859) (node 176879) _ (inc z)
    ltac:(vm_compute;reflexivity) G ltac:(split;[apply Z.mod_pos_bound;lia|exact A])) as F.
 change (word st 176883=firstbit z) in F.
 assert (Y:good d st 8 (node 176883) (firstbit z)) by
  (rewrite <-F;exact (PhysicalPc.get _ _ H 176883 8 513 236 ltac:(vm_compute;auto))).
 pose proof (StateNextBalance.subtract _ _ H (node 176883) (RV.lit 8 1) _ 1 176919 517 341
    ltac:(vm_compute;reflexivity) Y ltac:(split;[lia|reflexivity])) as W.
 pose proof (invert 176921 519 160 (node 176919) _ ltac:(vm_compute;reflexivity) W) as V.
 assert (N:PhysicalGuard.read d st 176889 (negb (z=?0))).
 { apply (compute _ _ H 176889 1 509 125 (VExprUniOp VUniOr (node 176859)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node in *. cbn [evalExpr] in Q |- *. rewrite Q.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 256=?0)))))=value 1 (Z.b2z (negb (z=?0)))).
   rewrite (Z.mod_small _ _ B). destruct (z=?0);reflexivity. }
 pose proof (LoadLogic.mux _ _ H 176929 521 278 8 176889 (node 176921) (RV.lit 8 0) _ _ 0 ltac:(vm_compute;reflexivity)
    ltac:(lia) N V ltac:(split;[lia|reflexivity])) as U.
 unfold blocked. destruct (z=?0);exact U.
Qed.
Lemma unblocked i : (i<8)%nat -> flag st (id (lp (item i)))=true ->
 Z.testbit (word st 176859) (Z.of_nat i)=false.
Proof.
 intros I N. pose proof (PhysicalPc.get _ _ H 176859 8 507 206 ltac:(vm_compute;auto)) as G.
 pose proof (mask _ G) as U. apply (blocked_bit _ _ (proj1 G) I).
 rewrite <- (MatchFtqBus.same _ _ _ _ _ U).
 set (t:=Tap 176929 8 (Some (Z.of_nat i)) 521 278).
 destruct (good_tap _ _ H 1 t ltac:(lia) ltac:(split;[vm_compute;auto|unfold t;cbn [offset size];lia])) as [B T].
 rewrite <-Reclaim.extract by lia.
 change ((Bus.pick st 1 t=?1)=false).
 destruct (Bus.pick st 1 t=?1) eqn:R;[|reflexivity].
 apply Z.eqb_eq in R. rewrite R in T.
 assert (Q:PhysicalGuard.read d st (id (lp (item i))) false).
 { apply (compute _ _ H _ _ _ _ _ _ (pins i I)).
   change (ev d st (RV.resize 1 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 t))))=value 1 0).
   unfold ev,RV.resize,RV.cast in T |- *. cbn [evalExpr]. rewrite T. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Q) in N. discriminate.
Qed.
Lemma valid i : (i<8)%nat -> flag st (id (lp (item i)))=true ->
 Z.testbit (word st 176835) (Z.of_nat i)=true ->
 Z.testbit (word st 176844) (Z.of_nat i)=true.
Proof.
 intros I P X. pose proof (unblocked i I P) as Y.
 pose proof (PhysicalPc.get _ _ H 176844 8 504 459 ltac:(vm_compute;auto)) as G.
 pose proof (invert 176853 504 856 (node 176844) _ ltac:(vm_compute;reflexivity) G) as V.
 pose proof (StateNextOnehot.band _ _ H (L 176859 507 206) (node 176835) (node 176853) (word st 176835) _
    ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 176835 8 392 8 ltac:(vm_compute;auto)) V) as E.
 change (id (L 176859 507 206)) with 176859 in E.
 rewrite E,Z.land_spec,X in Y. cbn [andb] in Y.
 pose proof (proj1 G) as B. rewrite <-(Z.mod_small _ _ B) in Y.
 rewrite RobMask.inverted in Y by lia. now apply negb_false_iff.
Qed.
End Circuit.
End CsrPathFreeBlock.
