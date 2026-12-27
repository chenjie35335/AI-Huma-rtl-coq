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
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdBrPush HumaDutWbRobEnqueue
 HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBGrantAt
 HumaDutNpcDeepTagMarked HumaDutNpcDeepMaskBase HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery
 HumaDutRobDoneHistory HumaDutRobDoneOccupancy HumaDutRobDoneProgress.
From Huma Require Import HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdBrControl HumaDutNpcDeepLdPolicy
 HumaDutNpcDeepLdFlow HumaDutNpcDeepLdBound HumaDutNpcDeepPartGeneration HumaDutStqFastTypeQPlain
 HumaDutRobDoneIndex HumaDutRobDonePhysical HumaDutRobDone HumaDutRobDoneSpan
 HumaDutWbRobCapture HumaDutWbRobExpected HumaDutWbRobTransition HumaDutWbRobGroup HumaDutWbRobClass
 HumaDutMatchDispatch HumaDutLdOwnerRank HumaDutLdOwnerOrigin HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift.
From Huma Require Import HumaDutNpcDeepLdIssue HumaDutNpcDeepLdStore HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepLdWrite HumaDutNpcDeepLdMask HumaDutNpcDeepLdKeep HumaDutNpcDeepLdControl
 HumaDutNpcDeepLdFree HumaDutNpcDeepLdResponse HumaDutNpcDeepPartSource HumaDutNpcDeepTagUnited
 HumaDutFrontRetired HumaDutWbRobFall HumaDutNpcDeepJointAlive HumaDutStqFastTypeQBUnited
 HumaDutStqFastTypeQRWindow.
From Huma Require Import HumaDutPipelineSyncPl12Failed HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutStqFastTypeQPlain.
Module PipelineSyncDrobEnd.
Import NpcDeepLdWindow WbRobRetained NpcDeepLdFlow.
Lemma finish init env s t q:
 DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s (S t) -> (0<t)%nat -> 0<=q<64 ->
 let st:=fst(s t) in NpcDeepLdKeep.state st q=9 -> NpcDeepLdKeep.writing st q=true ->
 NpcDeepLdIqLsuFault.failed st q=true ->
 pushed s q t=false -> present s q (S t)=false.
Proof.
 intros L N T Q st S9 W Fail F.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as (d&H&R).
 pose proof (PipelineSyncPl12Failed.clear _ _ _ H Q Fail) as D.
 assert (A:ExLoadAgUpdate.accepted st q=false).
 { apply not_true_iff_false. intro X.
   pose proof (NpcDeepLdArrival.prior _ _ _ _ _ P Q T X) as Z.
   destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ P Z) as (k&m&B&Y).
   pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) t ltac:(lia) _ Q Z k m B Y) as [_ X0].
   pose proof (NpcDeepLdArmed.armed _ _ _ _ _ P Q X0) as C. unfold st in S9. congruence. }
 clear P.
 destruct (NpcDeepLdFree.release d st q H R Q W A D) as [P E].
 assert (U:NpcDeepLdFlush.replay st q=false).
 { destruct (NpcDeepLdFlush.replay st q) eqn:G;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed d st H q Q G)) as Z0.
   pose proof (NpcDeepLdResponse.response d st H q Q W) as Y.
   unfold NpcDeepLdResponse.returning,NpcDeepLdKeep.state in Y. rewrite Z0 in Y. discriminate. }
 destruct (present s q (S t)) eqn:Y;[|reflexivity].
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q Y)) as Z0.
 change (word (fst(s(S t))) (LdOwnerRead.ff q 24)=word st (ReadZero.id (NpcDeepLdGate.incoming q))) in Z0.
 unfold present,NpcDeepLdState.busy in Y. unfold pushed in F. fold st in F.
 rewrite Z0,(NpcDeepLdFlush.forward d st H _ Q) in Y. unfold NpcDeepLdFlush.value_in in Y.
 rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset d st H _ Q))),P,E,F in Y.
 destruct (NpcDeepLdFlush.killed st q);discriminate.
Qed.
End PipelineSyncDrobEnd.
