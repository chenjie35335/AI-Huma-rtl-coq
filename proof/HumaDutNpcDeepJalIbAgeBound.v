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

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit HumaDutNpcDeepJalIbAgeSpace.
Import NpcDeepJalIbAgeCommit NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalIbAgeCounter HumaDutNpcDeepJalIbAgeGate.

From Huma Require Import HumaDutNpcDeepJalIbAgeLedger HumaDutNpcDeepJalIbAgeRestart.
Import NpcDeepJalIbAgeLedger.
Module NpcDeepJalIbAgeBound.
Theorem retained init env s h j:DutTrace.legal init env s j -> (h<j)%nat -> alloc (cycle s h)=1 ->
 (forall x,(h<=x<j)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false) ->
 0<=older s h j ->
 (forall x,(h<x<j)%nat -> flag (cycle s x) 236994=true -> 0<groups s h (S x)) ->
 valid s h j.
Proof.
 induction j as [|j IH];intros L T E W O Y;[lia|].
 destruct (W j ltac:(lia)) as [P N].
 destruct (Nat.eq_dec h j) as [->|X];[exact (born _ _ _ _ L P N E O)|].
 apply (NpcDeepJalIbAgeLedger.advance _ _ _ _ _ L P N);[|exact O|apply Y;lia].
 apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia|exact E|intros;apply W;lia| |intros;apply Y;assumption || lia].
 pose proof (older_le s h j (S j) ltac:(lia));lia.
Qed.
Definition stable env s k t m:=
 forall a h i,rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 forall v,(a<v<k)%nat -> 64<NpcDeepJalIbAgeRestart.span s h (S a) v+alloc (cycle s v) ->
 0<=older s h v /\
 (forall x,(S t<=x<v)%nat -> flag (cycle s x) 236994=true -> 0<groups s h (S x)).
Theorem protect init env s k t m:
 DutTrace.legal init env s k -> (t<k)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 (forall x,(S t<=x<k)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false) ->
 stable env s k t m -> NpcDeepJalIbAgeRestart.stable env s k t m.
Proof.
 intros L T E W G a h i A O v V M.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (NpcDeepJalIbAgeCover.through_decode _ _ _ _ _ _ _ _ P E A O) as [(Q&_&F&_) D].
 destruct (NpcDeepJalIbAgeOrigin.available _ _ _ _ _ _ P E A) as (h'&i'&O'&B&U).
 rewrite O in O'. inversion O';subst h' i'.
 assert (R:forall x,(h<=x<S t)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false /\ flag (cycle s x) 236994=false).
 { intros x X. assert (Y:running env s x=true) by (destruct (Nat.lt_ge_cases x a);[apply U|apply D];lia).
   apply andb_true_iff in Y as [Z C]. apply negb_true_iff in C.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d H].
   exact (conj Z (NpcDeepJalIbAgeTail.normal d (cycle s x) H C)). }
 destruct (G a h i A O v V M) as [Z Y].
 pose proof (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) as Lv.
 destruct (Frame.at_edge _ _ _ _ Lv) as [d H].
 apply (safe_write d s h v H);[|lia].
 apply (retained init env s h v Lv ltac:(lia) F);[|exact Z|].
 - intros x X. destruct (Nat.lt_ge_cases x (S t));[destruct (R x ltac:(lia)) as [J [K _]];auto|apply W;lia].
 - intros x X K. destruct (Nat.lt_ge_cases x (S t));[destruct (R x ltac:(lia)) as [_ [_ J]];congruence|apply Y;auto;lia].
Qed.
Theorem allocation init env s k l t m:DutTrace.legal init env s k ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> stable env s k t m ->
 evidence env s k (packet s t m).
Proof.
 intros L E (i&B&W&R) J S0.
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L B (NpcDeepBackRead.current _ _ l _ H I R)) as U.
 exact (NpcDeepJalIbAgeOrigin.allocation _ _ _ k t m L ltac:(lia) E J
   (NpcDeepJalIbAgeCover.protect _ _ _ k t m L ltac:(lia) E U (NpcDeepJalIbAgeRestart.protect _ _ _ k t m L ltac:(lia) E U (protect _ _ _ k t m L ltac:(lia) E U S0)))).
Qed.
End NpcDeepJalIbAgeBound.
