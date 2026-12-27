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

From Huma Require Import HumaDutNpcDeepJalRecPosition HumaDutNpcDeepJalRecPop.
Module NpcDeepJalRecOrder.
Import NpcDeepJalRecPosition.
Lemma same init env s j:DutTrace.legal init env s (S j) ->
 forall x y h g,0<=x<=y -> y<size (cycle s (S j)) ->
 stored s (S j) x h -> stored s (S j) y g -> (h<=g)%nat.
Proof.
 induction j as [|j IH];intros L x y h g X Y D E.
 - pose proof (birth _ _ _ _ D). pose proof (birth _ _ _ _ E);lia.
 - pose proof (birth _ _ _ _ D). destruct (Nat.lt_ge_cases g (S j)) as [G|G];[|lia].
   destruct (previous _ _ _ _ g y L ltac:(lia) E G) as [B [T U]].
   set (st:=cycle s (S j)) in *.
   pose proof (RobTally.range (accepted st) 8) as A. fold (pop st) in A.
   exact (IH (DutEdge.previous _ _ _ _ L) (pop st+x) (pop st+y) h g ltac:(lia) B (U x h X D) T).
Qed.
Lemma older init env s a m h i j:DutTrace.legal init env s (S j) -> (0<a<S j)%nat ->
 (m<8)%nat -> StqFastTypeQBOrigin.accepted (cycle s a) m ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) ->
 forall y g,0<=y<size (cycle s (S j)) -> stored s (S j) y g -> (h<=g)%nat.
Proof.
 induction j as [|j IH];intros L A M V O y g Y E;[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj2 (proj2 (proj2 V))) as Q.
 assert (B:(h<=a)%nat) by (destruct (distance init env s a m h i P ltac:(lia) M Q O) as [B|[B _]];lia).
 all:destruct (Nat.lt_ge_cases g a) as [G|G];[|lia].
 all:destruct (previous _ _ _ _ g y L Y E ltac:(lia)) as [Z [D _]].
 all:set (st:=cycle s (S j)) in *;pose proof (RobTally.range (accepted st) 8) as R;fold (pop st) in R.
 all:destruct (Nat.eq_dec a (S j)) as [U|U].
 2:exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) M V O (pop st+y) g ltac:(fold st;lia) D).
 all:subst a; fold st in V,O,Q.
 all:assert (N:NpcDeepJalIbQueue.bypass st=false) by (rewrite (empty d st H),Z.eqb_neq;lia).
 all:pose proof (NpcDeepJalRecPop.prefix d st _ H M N V) as T.
 all:unfold NpcDeepJalIbQueue.origin in O;cbv zeta in O;fold st in O;rewrite N,(NpcDeepJalIbAgeOrigin.read d st _ H M) in O.
 all:destruct (NpcDeepJalIbQueue.last _ _ _) eqn:F;[injection O as B0 I0;subst h|discriminate].
 all:exact (same _ _ _ _ (DutEdge.previous _ _ _ _ L) (Z.of_nat m) (pop st+y) _ _ ltac:(lia) Z F D).
Qed.
Lemma ordered init env s a m h i b n g q:DutTrace.legal init env s b ->
 (0<a)%nat -> (m<8)%nat -> (n<8)%nat ->
 StqFastTypeQBOrigin.accepted (cycle s a) m -> StqFastTypeQBOrigin.accepted (cycle s b) n ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) -> NpcDeepJalIbQueue.origin s b n=Some(g,q) ->
 (a<b \/ (a=b /\ m<=n))%nat -> (h<=g)%nat.
Proof.
 intros L A M N V W O P T.
 destruct b as [|j];[lia|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (room d (cycle s (S j)) H _ N (proj2 (proj2 (proj2 W)))) as R.
 unfold NpcDeepJalIbQueue.origin in P. cbv zeta in P. unfold real in R.
 destruct (NpcDeepJalIbQueue.bypass _) eqn:B.
 - injection P as D _. subst g.
   destruct (distance init env s a m h i (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) A M (proj2 (proj2 (proj2 V))) O) as [X|[X _]];lia.
 - rewrite (NpcDeepJalIbAgeOrigin.read d (cycle s (S j)) _ H N) in P.
   destruct (NpcDeepJalIbQueue.last _ _ _) eqn:E;[injection P as D _;subst g|discriminate].
   destruct T as [K|[K J]].
   + exact (older init env s a m h i j L ltac:(lia) M V O (Z.of_nat n) _ ltac:(lia) E).
   + subst a. unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O. rewrite B,(NpcDeepJalIbAgeOrigin.read d (cycle s (S j)) _ H M) in O.
     destruct (NpcDeepJalIbQueue.last _ _ _) eqn:F;[injection O as C _;subst h|discriminate].
     exact (same _ _ _ _ L (Z.of_nat m) (Z.of_nat n) _ _ ltac:(lia) R F E).
Qed.
End NpcDeepJalRecOrder.
