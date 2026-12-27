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
From Huma Require Import HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdFlow HumaDutNpcDeepLdPolicy
 HumaDutNpcDeepLdBound HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutNpcDeepPartGeneration.
Module NpcDeepLdBrControl.
Import NpcDeepLdWindow NpcDeepLdFlow.
Definition local (s:nat->IFF) j:=
 forall t,(0<t<j)%nat -> let st:=fst(s t) in let after:=fst(s(S t)) in
 forall q,0<=q<64 -> (flag st 57664=false -> owned st after q) /\ occupied st q.
Lemma maintained init env s j q: DutTrace.legal init env s j -> 0<=q<64 ->
 RobHistory.redirects env s j -> StqFastTypeQBUnited.grants env s j ->
 local s j -> active s j q.
Proof.
 induction j as [|j IH];intros L Q D G A;[intros t T;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 specialize (IH P Q ltac:(intros t T;apply D;lia) ltac:(intros t T;apply G;lia) ltac:(intros t T;apply A;lia)).
 intros t T. destruct (Nat.eq_dec t j) as [->|E];[|exact (IH t ltac:(lia))].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (A j T q Q) as [Y O].
 pose proof (keeps _ _ _ _ _ L Q O (NpcDeepLdBound.response _ _ H _ Q)) as R.
 split;[exact R|]. split;[exact (NpcDeepLdFlush.clear _ _ _ _ _ L Q)|].
 destruct (flag (fst(s j)) 57664) eqn:F;[|exact (Y eq_refl)].
 intros B N x X U. rewrite F.
 exact (NpcDeepLdBrLive.recover _ _ _ _ _ L (proj1 T) Q D (G j T) IH
   (R B N) B N F x X U).
Qed.
Theorem reduce init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local s j -> NpcDeepLdPolicy.local s j.
Proof.
 intros L N A t T st after q Q.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as [D [_ G]].
 split;[exact (proj2 (proj2 (maintained _ _ _ _ _ L Q D G A t T)))|exact (proj2 (A t T q Q))].
Qed.
Theorem fresh init env s j n : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdPolicy.fresh _ _ _ _ _ L (reduce _ _ _ _ L N A)). Qed.
End NpcDeepLdBrControl.
