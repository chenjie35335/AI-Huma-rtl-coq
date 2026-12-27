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

Module NpcDeepJalRecPosition.
Definition stored s j x h:=NpcDeepJalIbQueue.last s j (slot (cycle s j) x)=Some h.
Lemma birth s j x h:stored s j x h -> (h<j)%nat.
Proof.
 unfold stored. generalize (slot (cycle s j) x). intro r.
 induction j as [|j IH];cbn [NpcDeepJalIbQueue.last];[discriminate|].
 destruct (writes _ _);intro E;[injection E as ->|specialize (IH E)];lia.
Qed.
Lemma exclude init env s j x:DutTrace.legal init env s (S j) ->
 let st:=cycle s (S j) in 0<=x<size st -> writes st (slot st x)=false.
Proof.
 intros L st X. destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (proj1 (maintained _ _ _ _ L)) as T. fold st in T.
 pose proof (bound d st D (cap _ _ _ _ L)) as B.
 set (r:=slot st x).
 assert (I:(r<64)%nat) by (unfold r,slot;pose proof (Z.mod_pos_bound (head st+x) 64 ltac:(lia));lia).
 destruct (writes st r) eqn:W;[|reflexivity].
 assert (G:Nat.ltb r 64=true) by (apply Nat.ltb_lt;lia).
 assert (A:flag st (id (valid_pin r))=true) by (unfold valid_pin;rewrite G;exact W).
 destruct (proj1 (valid d st r D ltac:(lia)) A) as (i&M&V).
 unfold live,destination,target,index in V. rewrite G,(firing d st _ D M),!andb_true_iff,Z.eqb_eq in V.
 destruct V as [[P Q] E]. pose proof (strict st i 8 M Q) as R.
 unfold push in B. rewrite P in B.
 pose proof (RobTally.range (on st) i) as U. fold (NpcDeepJalIbRank.count st i) in U.
 fold (tail st) in E. rewrite T,Z.add_mod_idemp_l in E by lia.
 unfold r,slot in E. rewrite Z2Nat.id in E by (apply Z.mod_pos_bound;lia).
 pose proof (Z.div_mod (head st+x) 64 ltac:(lia)).
 pose proof (Z.div_mod (head st+size st+NpcDeepJalIbRank.count st i) 64 ltac:(lia)). lia.
Qed.
Lemma previous init env s j h y:DutTrace.legal init env s (S(S j)) ->
 let st:=cycle s (S j) in let nxt:=cycle s (S(S j)) in
 0<=y<size nxt -> stored s (S(S j)) y h -> (h<S j)%nat ->
 pop st+y<size st /\ stored s (S j) (pop st+y) h /\
 (forall x g,0<=x<=y -> stored s (S(S j)) x g -> stored s (S j) (pop st+x) g).
Proof.
 intros L st nxt Y E I. pose proof (transition _ _ _ _ L) as (A&_&C). fold st nxt in A,C.
 destruct (_ && _);[|lia].
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d D].
 pose proof (fits d st D) as F. pose proof (proj1 (advance d st D (cap _ _ _ _ P))) as J.
 assert (G:forall x,slot nxt x=slot st (pop st+x)).
 { intro x. unfold slot. rewrite A,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }
 unfold stored in E. fold nxt in E. rewrite G in E. cbn [NpcDeepJalIbQueue.last] in E. fold st in E.
 destruct (writes st (slot st (pop st+y))) eqn:W;[injection E as E;lia|].
 assert (K:pop st+y<size st).
 { destruct (Z_lt_ge_dec (pop st+y) (size st));[assumption|].
   pose proof (written d st (pop st+y-size st) D ltac:(lia)) as V.
   pose proof (proj1 (maintained _ _ _ _ P)) as T. fold st in T.
   unfold address in V. fold (tail st) in V. rewrite T,Z.add_mod_idemp_l in V by lia.
   replace (head st+size st+(pop st+y-size st)) with (head st+(pop st+y)) in V by lia.
   fold (slot st (pop st+y)) in V. congruence. }
 split;[exact K|]. split;[exact E|]. intros x g X.
 unfold stored. fold st nxt. rewrite G. cbn [NpcDeepJalIbQueue.last]. fold st.
 pose proof (exclude _ _ _ _ (pop st+x) P ltac:(fold st;lia)) as EX. fold st in EX. rewrite EX. auto.
Qed.
End NpcDeepJalRecPosition.
