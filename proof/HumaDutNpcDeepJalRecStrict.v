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

From Huma Require Import HumaDutNpcDeepJalRecFinal.
Module NpcDeepJalRecStrict.
Import NpcDeepJalRecFinal.
Lemma earlier init env s a m h i j:DutTrace.legal init env s (S j) -> (0<h<=a /\ a<S j)%nat ->
 (m<8)%nat -> StqFastTypeQBOrigin.accepted (cycle s a) m ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) -> final (cycle s h) i ->
 forall y,0<=y<size (cycle s (S j)) -> stored s (S j) y h -> False.
Proof.
 induction j as [|j IH];intros L A M V O Q y Y E;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (st:=cycle s (S j)) in *. set (nxt:=cycle s (S(S j))) in *.
 pose proof (fits d st H) as R.
 destruct (Nat.eq_dec a (S j)) as [U|U].
 2:{ destruct (previous _ _ _ _ h y L Y E ltac:(lia)) as [Z [D _]]. fold st in Z.
     exact (IH P ltac:(lia) M V O Q (pop st+y) ltac:(fold st;lia) D). }
 subst a. fold st in V,O. unfold NpcDeepJalIbQueue.origin in O;cbv zeta in O;fold st in O.
 destruct (NpcDeepJalIbQueue.bypass st) eqn:B.
 - injection O as X I. subst h i. fold st in Q.
   pose proof (NpcDeepJalRecFinal.range _ _ Q) as W.
   pose proof (NpcDeepJalRecBypass.prefix d st _ H M B V) as J.
   rewrite (empty d st H),Z.eqb_eq in B.
   pose proof (transition _ _ _ _ L) as (_&_&C). fold st nxt in C.
   pose proof (proj1 (advance d st H (cap _ _ _ _ P))) as F. destruct (_ && _);lia.
 - rewrite (NpcDeepJalIbAgeOrigin.read d st _ H M) in O.
   destruct (NpcDeepJalIbQueue.last _ _ _) eqn:D;[injection O as X I;subst i|discriminate].
   rewrite X in D. assert (K:stored s (S j) (Z.of_nat m) h) by exact D.
   pose proof (birth _ _ _ _ K).
   destruct (previous _ _ _ _ h y L Y E ltac:(lia)) as [Z [G _]].
   pose proof (NpcDeepJalRecPop.prefix d st _ H M B V) as T.
   exact (tailword _ _ _ _ P (Z.of_nat m) (pop st+y) h ltac:(lia) Z ltac:(lia) K G Q).
Qed.
Theorem order init env s a m h i b n g q:DutTrace.legal init env s b ->
 (0<h<=a)%nat -> (m<8)%nat -> (n<8)%nat ->
 StqFastTypeQBOrigin.accepted (cycle s a) m -> StqFastTypeQBOrigin.accepted (cycle s b) n ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) -> NpcDeepJalIbQueue.origin s b n=Some(g,q) ->
 (a<b \/ (a=b /\ m<n))%nat -> final (cycle s h) i -> (h<g)%nat.
Proof.
 intros L A M N V W O P T Q.
 pose proof (NpcDeepJalRecOrder.ordered init env s a m h i b n g q L ltac:(lia) M N V W O P ltac:(lia)).
 destruct (Nat.eq_dec h g) as [->|K];[exfalso|lia].
 destruct b as [|j];[lia|]. destruct (Frame.at_edge _ _ _ _ L) as [d H0].
 pose proof (room d (cycle s (S j)) H0 _ N (proj2 (proj2 (proj2 W)))) as R.
 unfold NpcDeepJalIbQueue.origin in P. cbv zeta in P. unfold real in R.
 destruct (NpcDeepJalIbQueue.bypass _) eqn:B.
 - injection P as D _. subst g. assert (a=S j) by lia. subst a.
   unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O. rewrite B in O.
   injection O as I. subst i. pose proof (NpcDeepJalRecFinal.range _ _ Q). lia.
 - rewrite (NpcDeepJalIbAgeOrigin.read d (cycle s (S j)) _ H0 N) in P.
   destruct (NpcDeepJalIbQueue.last _ _ _) eqn:E;[injection P as D _;rewrite D in E|discriminate].
   destruct T as [K|[K J]].
   + exact (earlier init env s a m g i j L ltac:(lia) M V O Q (Z.of_nat n) ltac:(lia) E).
   + subst a. unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O.
     rewrite B,(NpcDeepJalIbAgeOrigin.read d (cycle s (S j)) _ H0 M) in O.
     destruct (NpcDeepJalIbQueue.last _ _ _) eqn:F;[injection O as C I;subst i|discriminate].
     rewrite C in F.
     exact (tailword _ _ _ _ L (Z.of_nat m) (Z.of_nat n) g ltac:(lia) R ltac:(lia) F E Q).
Qed.
End NpcDeepJalRecStrict.
