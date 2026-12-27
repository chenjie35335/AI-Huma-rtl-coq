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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue HumaDutFrontPacket HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.
From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank HumaDutSqCursor.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbCompare NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBFire HumaDutGprPositivePins.
From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutNpcDeepJalIbAgeOrigin HumaDutFrontTail HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
From Huma Require Import HumaDutNpcDeepJalIbAgeTail.
Import NpcDeepJalIbAgeTail.
From Huma Require Import HumaDutNpcDeepJalIbAgeDistance HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBSpan.
Import NpcDeepJalIbAgeDistance.
From Huma Require Import HumaDutNpcDeepJalIbAgeLaunch.
Import NpcDeepJalIbAgeLaunch.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead.

From Huma Require Import HumaDutStqFastTypeQBSiblings HumaDutReadTree.
Module NpcDeepJalRecBypass.
Lemma ready d st i:observed d st -> (i<8)%nat -> Z.of_nat i<push st ->
 flag st (id (bpin i))=true.
Proof.
 intros H I X.
 pose proof (proj2 (valid _ _ (64+i)%nat H ltac:(lia))) as D.
 unfold valid_pin in D. replace (Nat.ltb (64+i) 64) with false in D by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i in D by lia. apply D.
 unfold push in X. destruct (flag st 108053) eqn:Y;[|lia].
 destruct (RobEnqueue.onto (on st) 8 (Z.of_nat i) ltac:(unfold NpcDeepJalIbRank.count in X;lia))
   as (j&J&V&E).
 exists j. split;[assumption|]. unfold live,destination,target.
 replace (Nat.ltb (64+i) 64) with false by (symmetry;apply Nat.ltb_ge;lia).
 replace (64+i-64)%nat with i by lia. rewrite (firing _ _ _ H J),Y,V. unfold NpcDeepJalIbRank.count.
 rewrite E,Z.eqb_refl. reflexivity.
Qed.
Lemma active d st i m:observed d st -> (i<=m<8)%nat ->
 NpcDeepJalIbQueue.bypass st=true ->
 StqFastTypeQBOrigin.accepted st m -> consume st i=true.
Proof.
 intros H Z0 E0 (U&F&N0&W).
 pose proof (StqFastTypeQBPack.available H m ltac:(lia) W) as Y.
 pose proof (StqFastTypeQBSiblings.older H m i Z0 Y) as P.
 pose proof (room d st H m ltac:(lia) W) as R0.
 unfold real in R0. rewrite E0 in R0.
 assert (I:(i<8)%nat) by lia.
destruct (pins _ I) as (C&_&D). destruct (StqFastTypeQBPack.links _ I) as [E [N A]].
 destruct (StqFastTypeQBPrefix.muxes _ I) as [Z _].
 pose proof (LoadLogic.gate_neg _ _ H _ _ _ _ _ N (tap_bit _ _ H _ _ _ Z)) as V.
 pose proof (LoadLogic.gate_and _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ E) V) as B.
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ _ _ D
  (tap_bit _ _ H 127735 13 412 ltac:(vm_compute;auto))
  (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H _ _ _ C))
  (ReadTree.good_bit _ _ _ _ (below d st H i I))) as S.

 unfold consume,StqFastTypeQBFire.fire. rewrite U,F,N0. cbn [negb andb].
 unfold StqFastTypeQBPack.lane. rewrite (ReadRoute.bit_value _ _ _ _ B),(ReadRoute.bit_value _ _ _ _ S).
 unfold NpcDeepJalIbQueue.bypass in E0. unfold StqFastTypeQBPrefix.drop in P.
 rewrite E0,P. pose proof (ready d st i H I ltac:(lia)) as T.
 rewrite T. reflexivity.
Qed.
Lemma prefix d st m:observed d st -> (m<8)%nat ->
 NpcDeepJalIbQueue.bypass st=true ->
 StqFastTypeQBOrigin.accepted st m -> Z.of_nat m<pop st.
Proof.
 intros H M E A.
 assert (D:forall i,(i<=m)%nat -> accepted st i=true).
 { induction i;intro I;cbn [accepted].
   - exact (active d st _ _ H (conj I M) E A).
   - rewrite (IHi ltac:(lia)),(active d st _ _ H (conj I M) E A). reflexivity. }
 assert (F:forall i,(i<=S m)%nat -> RobTally.tally (accepted st) i=Z.of_nat i).
 { induction i as [|i IH];intro I;[reflexivity|]. cbn [RobTally.tally].
   rewrite (IH ltac:(lia)),(D i ltac:(lia)). cbn [Z.b2z];lia. }
 pose proof (F (S m) ltac:(lia)) as J. unfold pop.
 assert (K:forall j,(S m<=j)%nat -> Z.of_nat (S m)<=RobTally.tally (accepted st) j).
 { intros j B. induction B;[lia|]. cbn [RobTally.tally]. destruct (accepted st _);cbn [Z.b2z];lia. }
 specialize (K 8%nat ltac:(lia));lia.
Qed.
End NpcDeepJalRecBypass.
