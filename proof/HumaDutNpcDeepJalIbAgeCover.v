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
Module NpcDeepJalIbAgeCover.
Definition ordinary env s b j:=forall x,(b<=x<j)%nat -> running env s x=true.
Theorem through_decode init env s t m a h i:DutTrace.legal init env s (S t) ->
 RobEnqueue.active (cycle s (S t)) m -> rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) ->
 safe s h (S a) (size (cycle s a)+push (cycle s a)-Z.of_nat m) /\ ordinary env s a (S t).
Proof.
 intros L E T O.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L ltac:(lia) E) as (b&B&C&U&_&_&_&V).
 rewrite T in B. inversion B;subst b.
 assert (P:(0<a)%nat) by (destruct a;[rewrite (begin_reset _ _ _ _ L) in U;discriminate|lia]).
 pose proof (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L ltac:(lia) E T) as N.
 assert (W:ordinary env s a (S t)).
 { intros x X. destruct (N x X) as [Y Z].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d H].
   unfold running. rewrite Y,(NpcDeepJalIbAgeLaunch.normal d (cycle s x) H Z). reflexivity. }
 split;[|exact W].
 exact (launch _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) P (proj1 E)
   (W a ltac:(lia)) V O).
Qed.
Lemma later init env s h b j n:DutTrace.legal init env s j -> safe s h b n -> (b<=j)%nat ->
 ordinary env s b j -> age s h j<=64 -> safe s h j 64.
Proof.
 induction j as [|j IH];intros L Q R U A.
 - destruct Q as (T&_);lia.
 - destruct (Nat.eq_dec b (S j)) as [->|K].
   + destruct Q as (T&B&E). split;[exact T|split;[lia|exact E]].
   + pose proof (range (cycle s j)) as V. rewrite clock in A.
     destruct (IH (DutEdge.previous _ _ _ _ L) Q ltac:(lia) ltac:(intros x X;apply U;lia) ltac:(lia)) as (T&B&E).
     apply (step _ _ _ _ _ (age s h j) _ L (U j ltac:(lia)));[split;[exact T|split;[lia|exact E]]|exact A|lia].
Qed.
Definition guarded s t k a h:=
 forall v,(a<v<k)%nat ->
 (64<age s h (S v) \/ exists x,(S t<=x<v)%nat /\ flag (cycle s x) 236994=true) ->
 MatchFtqEdge.writes (cycle s v) (ftq (cycle s h))=false.
Definition stable env s k t m :=
 forall a h i, rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some (h,i) -> guarded s t k a h.
Theorem protect init env s k t m:
 DutTrace.legal init env s k -> (t<k)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 (forall x,(S t<=x<k)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false) ->
 stable env s k t m -> NpcDeepJalIbAgeOrigin.stable env s k t m.
Proof.
 intros L T E W G a h i A O.
 destruct (through_decode _ _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) E A O) as [Q D].
 intros v B. destruct (Nat.lt_ge_cases v (S a)) as [J|J].
 - destruct Q as (_&_&_&_&N). apply N;lia.
 - specialize (G a h i A O v ltac:(lia)).
   destruct (Z_le_gt_dec (age s h (S v)) 64) as [Y|Y];[|apply G;left;lia].
   destruct (MatchFtqEdge.writes (cycle s v) (word (cycle s h) 255825)) eqn:F.
   + exfalso. assert (R:ordinary env s (S a) v).
     { intros x X. destruct (Nat.lt_ge_cases x (S t)) as [N|N];[apply D;lia|].
       destruct (W x ltac:(lia)) as [P Z].
       assert (H:flag (cycle s x) 236994=false).
       { destruct (flag (cycle s x) 236994) eqn:M;[|reflexivity].
         assert (U:MatchFtqEdge.writes (cycle s v) (ftq (cycle s h))=false) by (apply G;right;exists x;split;[lia|assumption]).
         unfold ftq,cycle,MatchReplay.at_cycle in *. congruence. }
       destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d X0].
       unfold running. rewrite P,(NpcDeepJalIbAgeLaunch.normal d (cycle s x) X0 (conj Z H)). reflexivity. }
     rewrite clock in Y. pose proof (range (cycle s v)).
     destruct (later _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) Q J R ltac:(lia)) as (_&M&_&U&_).
     pose proof (separated _ _ _ U ltac:(lia) Y) as Z. unfold ftq,cycle,MatchReplay.at_cycle in *. congruence.
   + reflexivity.
Qed.
End NpcDeepJalIbAgeCover.
