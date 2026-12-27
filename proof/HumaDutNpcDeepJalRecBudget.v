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

From Huma Require Import HumaDutNpcDeepJalRecBefore HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCounter HumaDutNpcDeepJalIbAgeShift
 HumaDutNpcDeepJalIbAgeCommit HumaDutRobDoneRecovery HumaDutRobDoneCursor HumaDutRobDoneCapacity.
Import NpcDeepJalRecBefore NpcDeepJalIbAgeSpace.
Module NpcDeepJalRecBudget.
Definition ok st:=existing st<=ftqcount st<=64.
Definition steady env s b j:=(b<=j)%nat /\ forall x,(b<=x<j)%nat -> running env s x=true.
Lemma latest init env s j:DutTrace.legal init env s (S j) ->
 exists b,start env s b /\ steady env s b (S j).
Proof.
 induction j as [|j IH];intro L.
 - exists (S O). split;[exists O;split;[auto|unfold running;rewrite (begin_reset _ _ _ _ L);reflexivity]|split;[lia|intros;lia]].
 - destruct (running env s (S j)) eqn:Y.
   + destruct (IH (DutEdge.previous _ _ _ _ L)) as (b&Q&R&W).
     exists b. split;[exact Q|]. split;[lia|]. intros x X. destruct (Nat.eq_dec x (S j));[subst;exact Y|apply W;lia].
   + exists (S(S j)). split;[exists (S j);auto|split;[lia|intros;lia]].
Qed.
Lemma regular init env s b j:DutTrace.legal init env s j -> steady env s b j ->
 forall x,(b<=x<j)%nat -> NpcDeepLifeWindow.running env s x /\ flag (cycle s x) 236994=false.
Proof.
 intros L [_ X] x B. specialize (X x B).
 apply andb_true_iff in X as [P C]. apply negb_true_iff in C.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d H].
 destruct (NpcDeepJalIbAgeTail.normal d (cycle s x) H C) as [G F]. exact (conj (conj P G) F).
Qed.
Lemma inputs_bound init env s k b j:DutTrace.legal init env s k -> valid env s k ->
 start env s b -> steady env s b j -> (j<=k)%nat ->
 input_count s j-input_count s b<=age s b j.
Proof.
 intros L V B X J. pose proof (WbRobRetained.prefix _ _ _ _ j L J) as P.
 destruct (Z_le_gt_dec (input_count s j) (input_count s b)) as [T|T].
 { pose proof (monotone s b j (proj1 X)). unfold age;lia. }
 destruct (NpcDeepJalRecRank.earlier init env s j b (input_count s j-1) P (proj1 X) ltac:(lia))
   as (u&m&U&E&F&D).
 assert (Z:(0<u)%nat) by (destruct B as (v&H&_);lia).
 destruct u as [|u];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S u) P ltac:(lia)) as P0.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ P0 Z E) as (a&A&_).
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ P0 E A) as (h&i&O&_).
 destruct (arrive init env s (S u) b m a h i P0 B ltac:(lia) E A O) as ([R K]&Y&_).
 pose proof (NpcDeepJalRecBefore.earlier init env s k b h L V B (S u) m a i ltac:(lia) E A O
  ltac:(intros x Q;exact (proj1 (regular _ _ _ _ _ P X x ltac:(lia))))) as G.
 pose proof (monotone s (S h) j ltac:(lia)) as M. cbn [issued] in M. unfold age in *. lia.
Qed.
Definition balanced s b j:=ftqcount (cycle s j)-existing (cycle s j)=
 ftqcount (cycle s b)-existing (cycle s b)+age s b j-(input_count s j-input_count s b).
Theorem account init env s k b j:DutTrace.legal init env s k -> valid env s k ->
 start env s b -> ok (cycle s b) -> steady env s b j -> (j<=k)%nat ->
 ok (cycle s j) /\ balanced s b j.
Proof.
 intros L V B Q. induction j as [|j IH];intros X J.
 - destruct B as (v&H&_). destruct X;lia.
 - destruct (Nat.eq_dec b (S j)) as [->|D];[split;[assumption|unfold balanced,age;lia]|].
   pose proof (proj1 X) as J0.
   destruct (IH ltac:(split;[lia|intros;apply (proj2 X);lia]) ltac:(lia)) as [[K T] W].
   pose proof (WbRobRetained.prefix _ _ _ _ (S j) L J) as P.
   destruct (regular _ _ _ _ _ P X j ltac:(lia)) as [R F].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
   set (st:=cycle s j) in *. set (nxt:=cycle s (S j)) in *.
   pose proof (RobOccupancy.ordinary d st H F) as N.
   destruct (NpcDeepLifeWindow.next _ _ _ _ P R) as (_&U&_&C).
   change (fst (s j)) with st in U,C. change (fst (s (S j))) with nxt in C.
   rewrite N in C. unfold RobCapacity.bounded in U.
   pose proof (NpcDeepJalIbAgeSupply.sum _ _ _ _ (RobOccupancy.incoming st) P R N ltac:(lia)) as S0.
   fold st nxt in S0. rewrite <-C in S0. fold (existing nxt) in S0.
   pose proof (NpcDeepJalIbAgeCounter.update _ _ _ _ P) as E.
   rewrite (proj1 R) in E. unfold NpcDeepJalIbAgeCounter.next in E. rewrite (proj2 R) in E.
   change (fst (s j)) with st in E. change (fst (s (S j))) with nxt in E. rewrite F in E.
   pose proof (NpcDeepJalIbAgeTail.range st) as A.
   assert (G:ftqcount st+alloc st<=64) by (destruct (Z.eq_dec (alloc st) 1) as [Y|Y];
    [pose proof (NpcDeepJalIbAgeGate.granted d st H Y)|];lia).
   pose proof (RobTally.range (NpcDeepJalIbAgeCommit.accepted st) 8) as AA.
   fold (NpcDeepJalIbAgeCommit.pop st) in AA.
   pose proof (inputs_bound _ _ _ _ _ _ L V B X J) as I.
   assert (O:0<=existing nxt).
   { unfold existing,ends. exact (proj1 (RobTally.range _ _)). }
   unfold balanced in W. fold st in W.
   unfold after in E. rewrite clock in I. cbn [input_count] in I. fold st in I. unfold ok in Q.
   rewrite Z.mod_small in E by lia.
   unfold balanced,ok. rewrite clock. cbn [input_count]. fold st nxt. lia.
Qed.
End NpcDeepJalRecBudget.
