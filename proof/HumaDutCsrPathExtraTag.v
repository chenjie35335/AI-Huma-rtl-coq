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
From Huma Require Import HumaDutCsrPathFreeValid HumaDutCsrPathFreeBlock.
From Huma Require Import HumaDutCsrPathFreeBits HumaDutCsrPathFreeOrigin HumaDutGprPermitFlow.
From Huma Require Import HumaDutCsrPathFreeReq HumaDutStateNextExclusive HumaDutCsrPathFreeTag.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeSum HumaDutExDivTrace HumaDutStateNextPushSpan HumaDutStateNextPushIndex HumaDutStateNextPoolHistory HumaDutStateNextSeed HumaDutCsrPathFreeZero.
From Huma Require Import HumaDutCsrPathFreeHead HumaDutCsrPathFreeRetire HumaDutCsrPathFreeOrigin HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathFreeSnapshot HumaDutSpecClock HumaDutSpecCheckpoint
 HumaDutSpecRegister HumaDutCsrPathFreeHole HumaDutCsrPathFreeGuard HumaDutStateNextPushEvent HumaDutStateNextReusedTag HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathFreeCursor HumaDutCsrPathFreeRecover.
From Huma Require Import HumaDutCsrPathFreeBudget HumaDutCsrPathFreeFire HumaDutCsrPathOldRelease
 HumaDutCsrPathOldLaunch HumaDutCsrPathOldMaintain HumaDutCsrPathOldSwitch HumaDutCsrPathOldLookup
 HumaDutSpecTimeline HumaDutSpecSwitch.
From Huma Require Import HumaDutCsrPathExtraRat HumaDutStateNextBundlePins HumaDutStateNextBundle
 HumaDutStateNextTag HumaDutGprPermit.
From Huma Require HumaStoreChecker.
Module CsrPathExtraTag.
Import StateNextRat StateNextBundlePins.
Lemma extract d st: observed d st -> rd d st 2=value 1 1 ->
 rename st 32=word st (id (tag_pin 32)).
Proof.
 intros H R.
  destruct (StateNextBundle.grouped_tree d st H 5 0 ltac:(cbn;lia)) as [_ [_ [v [E Bits]]]].
  change (ev d st (tree 5 0) = value 224 v) in E.
  pose proof (PhysicalPc.get d st H _ _ _ _ (positions 32 ltac:(lia))) as [X F].
  pose proof (join_value d st 7 224 (op (tag_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st grouped = value 231 (parts (word st (id (tag_pin 32))) v 7 224)) in J.
  assert (C : 0<=parts (word st (id (tag_pin 32))) v 7 224<2^231).
  { unfold parts. apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);
       try exact Z.lor_spec;try reflexivity;try lia.
    - rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.mod_pos_bound (word st (id (tag_pin 32))) (2^7) ltac:(lia)). lia.
    - pose proof (Z.mod_pos_bound v (2^224) ltac:(lia)). lia. }
  assert (GB : good d st 231 (RV.lit 231 reset_map) reset_map) by (split;[unfold reset_map;lia|reflexivity]).
  pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ true _ reset_map circuit ltac:(lia) R
    (conj C J) GB) as [_ U].
  unfold rename,pick,bundle. cbn [offset key]. unfold word at 1.
  rewrite (WbBase.observed_pin _ _ _ _ _ U).
 change (StqWrite.cut (parts (word st (id (tag_pin 32))) v 7 224) 224 7=word st (id (tag_pin 32))).
 rewrite StqWrite.cut_split by lia. change (224<?224) with false. cbv beta iota.
 change (224-224) with 0. rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Lemma capture init env s j:DutTrace.legal init env s (S j) ->
 word (fst(s (S j))) 256559=rename (fst(s j)) 32.
Proof.
 intro L. destruct (DutEdge.at_edge _ _ _ _ L) as [e [A U]].
 assert (F:Capture.ff 7 (Tap 256559 7 None 863 477) (bundle 32)) by (vm_compute;repeat split;discriminate).
 exact (Capture.capture _ _ _ A U _ _ _ F).
Qed.
Definition retiring st:=forall i,(i<8)%nat -> Reclaim.enabled st i=true -> Prf.preg st i<>0.
Lemma available st i: (i<8)%nat -> Dest.write st i=true ->
 (forall d,observed d st->Reclaim.enabled st i=true).
Proof.
 intros I W d H. unfold Dest.write in W. rewrite (Reclaim.permission _ _ H _ I) in W.
 rewrite !andb_true_iff in W. tauto.
Qed.
Lemma tags init env s j:DutTrace.legal init env s j ->
 (forall q,(0<q<=j)%nat -> ExDivTrace.rst env q=true -> retiring (fst(s q))) ->
 forall r,0<r<33 -> rename (fst(s j)) r<>0.
Proof.
 induction j as [|j IH];intros L U r R;destruct (MatchDecodeBus.reset _ _ _ _ L) as (d&H&T).
 - rewrite (GprPermit.reset0 _ _ _ _ L) in T.
   unfold rename,pick,bundle. cbn [offset key]. rewrite (StateNextTimeline.reset_bus _ _ H T).
   destruct (Z.eq_dec r 32) as [->|D];[discriminate|]. change (SpecSwitch.slice reset_map r<>0). rewrite SpecTimeline.reset_value by lia. lia.
 - destruct (MatchDecodeBus.powered _) eqn:K.
   2:{ unfold rename,pick,bundle. cbn [offset key]. rewrite (StateNextTimeline.reset_bus _ _ H T).
       destruct (Z.eq_dec r 32) as [->|D];[discriminate|]. change (SpecSwitch.slice reset_map r<>0).
       rewrite SpecTimeline.reset_value by lia. lia. }
   pose proof (U (S j) ltac:(lia) K) as V.
   specialize (IH (DutEdge.previous _ _ _ _ L) (fun q Q=>U q ltac:(lia)) r R).
   destruct (Z.eq_dec r 32) as [->|D].
   + rewrite (extract _ _ H T),(CsrPathExtraRat.arch _ _ H).
     destruct (CsrPathExtraRat.winner _ _) as [i|] eqn:F;[|now rewrite (capture _ _ _ _ L)].
     apply find_some in F as [B Y]. apply andb_true_iff in Y as [P _].
     apply V;[cbn [StateNextStep.newest In] in B;intuition lia|exact P].
   + destruct (proj1 (StateNextTimeline.all_registers r) ltac:(lia)) as (y&Y&Z).
     rewrite <-Z in IH |- *. rewrite (StateNextOverwrite.rat _ _ _ _ _ L (StateNextRetiredTag.run _ _ _ _ L K) Y).
     destruct (StateNextCondition.winner _ _) as [i|] eqn:F;[|now rewrite (physical_next _ _ _ _ _ L Y)].
     apply find_some in F as [B W]. apply andb_true_iff in W as [P _].
     assert (I:(i<8)%nat) by (cbn [StateNextStep.newest In] in B;intuition lia).
     exact (V i I (available _ _ I P _ H)).
Qed.
End CsrPathExtraTag.
