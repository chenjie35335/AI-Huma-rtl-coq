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

From Huma Require Import HumaDutNpcDeepJalRecPosition HumaDutNpcDeepJalRecPop HumaDutNpcDeepJalRecOrder HumaDutNpcDeepJalRecBypass.
Import NpcDeepJalRecPosition.

From Huma Require Import HumaDutNpcDeepJalRecFinal HumaDutNpcDeepJalRecStrict
 HumaDutNpcDeepJalIbAgePrefix HumaDutNpcDeepJalIbAgeSupply HumaDutNpcDeepJalIbAgeGuard HumaDutNpcDeepJalIbAgeLedger
 HumaDutNpcDeepJalIbAgeSpace HumaDutNpcDeepLifeWindow HumaDutRobDoneBase HumaDutRobDoneOccupancy HumaDutRobDoneDispatch
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBOrder.
Import NpcDeepJalRecFinal NpcDeepJalIbAgePrefix NpcDeepJalIbAgeSupply.

From Huma Require Import HumaDutNpcDeepJalRecRank HumaDutNpcDeepJalIbAgeStock.
Import NpcDeepJalRecRank.
Module NpcDeepJalRecBefore.
Definition start env s b:=exists u,b=S u /\ running env s u=false.
Lemma arrive init env s j b m a h i:
 DutTrace.legal init env s j -> start env s b -> (b<=j)%nat ->
 RobEnqueue.active (cycle s j) m -> rename_time env s j=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 (b<=h<=a /\ a<j)%nat /\ alloc (cycle s h)=1 /\ StqFastTypeQBOrigin.accepted (cycle s a) m /\
 (forall x,(h<=x<j)%nat -> running env s x=true).
Proof.
 intros L (u&->&Y) J E A I.
 destruct j as [|j];[lia|].
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L ltac:(lia) E) as (c&T&K&_&W).
 rewrite A in T;injection T as <-.
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ L E A) as (g&q&Q&B&U).
 rewrite I in Q. inversion Q;subst g q.
 destruct (NpcDeepJalIbAgeCover.through_decode _ _ _ _ _ _ _ _ L E A I) as [(_&_&F&_) D].
 assert (V:forall x,(h<=x<S j)%nat -> running env s x=true)
   by (intros x X;destruct (Nat.lt_ge_cases x a);[apply U|apply D];lia).
 split;[|exact (conj F (conj W V))].
 destruct (Nat.lt_ge_cases u h);[lia|specialize (V u ltac:(lia));congruence].
Qed.
Lemma monotone s a b:(a<=b)%nat -> issued s a<=issued s b.
Proof. induction 1;[lia|]. cbn [issued]. pose proof (NpcDeepJalIbAgeTail.range (cycle s m));lia. Qed.
Theorem earlier init env s k b h:
 DutTrace.legal init env s k -> valid env s k -> start env s b ->
 forall j n a i,(b<=j<k)%nat -> RobEnqueue.active (cycle s j) n ->
 rename_time env s j=Some a -> NpcDeepJalIbQueue.origin s a n=Some(h,i) ->
 (forall x,(b<=x<=j)%nat -> NpcDeepLifeWindow.running env s x) ->
 cost s j n-input_count s b <= age s b h.
Proof.
 intros L V B. induction h as [h IH] using lt_wf_ind. intros j n a i J E A I W.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as L0.
 destruct (arrive init env s j b n a h i L0 B ltac:(lia) E A I) as ([R T]&F&Y&D).
 destruct (Z_le_gt_dec (cost s j n) (input_count s b)) as [Z|Z].
 { pose proof (monotone s b h ltac:(lia)). unfold age;lia. }
 destruct (NpcDeepJalRecRank.previous init env s j b n (cost s j n-1) L0 ltac:(lia) E ltac:(lia))
   as (u&m&U&K&X&Q&C).
 assert (M:(0<u<=j)%nat) by (destruct B as (v&H&_);unfold StqFastTypeQBOrder.younger in K;lia).
 destruct u as [|u];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S u) L0 ltac:(lia)) as L1.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L1 ltac:(lia) X) as (c&P&_).
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ L1 X P) as (g&q&O&H&_).
 destruct (arrive init env s (S u) b m c g q L1 B U X P O) as ([R' T']&F'&Y'&_).
 pose proof (proj1 (StqFastTypeQBDispatchOrder.ordered init env s j (S u) m j n c a L0
    ltac:(lia) ltac:(lia) X E P A) K) as T0.
 assert (D0:(c<=a)%nat) by (unfold StqFastTypeQBOrder.younger in T0;lia).
 pose proof (NpcDeepJalRecStrict.order init env s c m g q a n h i
   (WbRobRetained.prefix _ _ _ _ a L0 ltac:(lia)) H (proj1 X) (proj1 E) Y' Y O I T0
   (V u m c g q ltac:(lia) (W (S u) ltac:(lia)) X P O Q)) as S0.
 pose proof (IH g S0 (S u) m c q ltac:(lia) X P O ltac:(intros;apply W;lia)) as N.
 pose proof (monotone s (S g) h S0) as G. cbn [issued] in G. unfold age in *. lia.
Qed.
End NpcDeepJalRecBefore.
