From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdControl HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdFlow HumaDutRobDoneRecovery HumaDutNpcDeepPartGeneration.
Module NpcDeepLdPacket.
Import NpcDeepLdKeep NpcDeepLdWindow NpcDeepLdState NpcDeepLdAg NpcDeepLdControl NpcDeepLdFlow.
Theorem advanced init env s t q :
 DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in let after:=fst(s(S t)) in
 occupied st q -> response st q -> vacancy st q -> progress st after q.
Proof.
 intros L Q st after O R V A. pose proof (proj1 (andb_prop _ _ A)) as B.
 assert (Y:ExLoadAgUpdate.accepted st q=false -> sent st q=true).
 { intro G. destruct (sent st q) eqn:X;[reflexivity|].
   pose proof (quiet _ _ _ _ _ L Q R B X G) as D. fold st after in D.
   unfold sent,busy in A. unfold state in D. rewrite D in A.
   destruct (LdOwnerUpdate.allocated st q);[discriminate|change (sent st q=true) in A;congruence]. }
 split;[|exact Y]. destruct (LdOwnerUpdate.allocated st q) eqn:K;[|reflexivity].
 specialize (V K). destruct (ExLoadAgUpdate.accepted st q) eqn:X.
 - rewrite (O X) in V. discriminate.
 - pose proof (proj1 (andb_prop _ _ (Y eq_refl))). congruence.
Qed.
Definition free (s:nat->IFF) m q :=
 forall t,(0<t<m)%nat -> vacancy (fst(s t)) q.
Theorem packet init env s j m q n :
 DutTrace.legal init env s j -> NpcDeepLdFlow.local s j ->
 (0<m<j)%nat -> 0<=q<64 -> free s m q ->
 selected (fst(s m)) q -> LdOwnerRead.index (fst(s m)) q=Z.of_nat n ->
 exists k a, ExLoadAgHistory.paired s m q k a /\
 ExLoadAgFinal.source s a q =
  (LdOwnerHistory.dispatched (fst(s k)) q, ExLoadAgUpdate.stored (fst(s m)) q) /\
 LdOwnerHistory.identity (fst(s m)) q=LdOwnerHistory.dispatched (fst(s k)) q /\
 RobRecover.live (fst(s m)) n /\ WbRobRetained.unallocated s (S k) (S m) n.
Proof.
 intros L C M Q F P T.
 destruct (controls _ _ _ _ L C q Q) as [A V].
 destruct (generation _ _ _ _ _ _ _ L M Q A (V m M P) T) as (k&W&R&Z0).
 assert (S0:steps s m q).
 { intros t J. destruct (C t ltac:(lia) q Q) as (_&O&B&_).
   exact (advanced _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) Q O B (F t J)). }
 pose proof (WbRobRetained.prefix _ _ _ _ m L ltac:(lia)) as D.
 destruct (NpcDeepLdAg.owner _ _ _ _ _ _ D Q W S0 (proj2 (proj2 (proj2 (C m M q Q))) P)) as (a&U&Y).
 exists k,a. split;[exact U|]. split;[exact Y|]. split;[|exact (conj R Z0)].
 rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ D Q).
 unfold LdOwnerHistory.provenance. now rewrite (recent _ _ _ _ W).
Qed.
Theorem fresh init env s j n : DutTrace.legal init env s j -> NpcDeepLdFlow.local s j ->
 NpcDeepPartGeneration.fresh s j n.
Proof.
 intros L A. exact (NpcDeepLdControl.fresh _ _ _ _ _ L (controls _ _ _ _ L A)).
Qed.
End NpcDeepLdPacket.
