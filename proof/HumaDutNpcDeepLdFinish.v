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
Module NpcDeepLdFinish.
Import NpcDeepLdWindow WbRobRetained NpcDeepLdFlow.
Lemma finish init env s t q:
 DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in NpcDeepLdControl.selected st q ->
 ExLoadAgUpdate.accepted st q=false -> NpcDeepLdFree.deferred st q=false ->
 pushed s q t=false -> present s q (S t)=false.
Proof.
 intros L Q st V A D F.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 assert (W:NpcDeepLdKeep.writing st q=true).
 { rewrite (NpcDeepLdWrite.actual d st H q Q). exact (NpcDeepLdMask.selected _ _ V). }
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
Definition exclusive (s:nat->IFF) t q :=
 let st:=fst(s t) in
 forall n,LdOwnerRead.index st q=Z.of_nat n -> present s q t=true -> pushed s q t=false ->
 WbRobTransition.clears s t n ->
 ~WbRobFall.int_hit st n /\
 (NpcDeepLdControl.selected st q ->
   ExLoadAgUpdate.accepted st q=false /\ NpcDeepLdFree.deferred st q=false).
Definition local (s:nat->IFF) j:=
 forall t,(0<t<j)%nat -> forall q,0<=q<64 -> exclusive s t q /\ occupied (fst(s t)) q.
Lemma ends init env s t q: DutTrace.legal init env s (S t) -> (0<t)%nat -> 0<=q<64 ->
 (forall r,0<=r<64 -> active s t r) ->
 (DutTrace.signal (env t) reset_n_id 1 1 -> StqFastTypeQRWindow.window (fst(s t))) ->
 exclusive s t q -> NpcDeepLdIssue.ends s t q.
Proof.
 intros L T Q O M B n X Y F C Z0.
 destruct (B n X Y F C) as [I J]. destruct Z0 as [A|A];[contradiction|].
 destruct (present s q (S t)) eqn:V;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (NpcDeepPartSource.source _ _ _ _ _ P A) as [(r&u&K&U&G&R&H&D)|S0].
 - assert (S0:NpcDeepLdControl.selected (fst(s t)) u) by (exists r;auto).
   destruct (Frame.at_edge _ _ _ _ P) as [d W].
   pose proof (NpcDeepLdWrite.delivered _ _ _ W H (NpcDeepLdBound.response d _ W _ H) S0) as Z.
   pose proof (NpcDeepLdDistinct.exclusive _ _ _ _ _ _ _ L T Q (O q Q) Y X H (O u H)
      (proj1 (andb_prop _ _ Z)) D) as E.
   subst u. destruct (J S0) as [A0 B0]. rewrite (finish _ _ _ _ _ L Q S0 A0 B0 F) in V. discriminate.
 - exact (False_rect _ (NpcDeepLdStore.excluded _ _ _ _ _ _ L T Q (O q Q) Y X
    (M (proj1 (NpcDeepLdState.step _ _ _ _ _ L Q V))) S0)).
Qed.
Theorem reduce init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local s j -> NpcDeepLdIssue.local s j.
Proof.
 intros L N A.
 pose proof (FrontRetired.pending _ _ _ _ L N) as U.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ L N U) as [D [_ G]].
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N U) as [_ [_ [W _]]].
 enough (V:forall t,(t<=j)%nat -> NpcDeepLdIssue.local s t) by (apply V;lia).
 induction t as [|t IH];intros B p E;[lia|].
 specialize (IH ltac:(lia)).
 destruct (Nat.eq_dec p t) as [->|F];[|apply IH;lia].
 intros q Q. destruct (A t ltac:(lia) q Q) as [X Y]. split;[|exact Y].
 pose proof (prefix _ _ _ _ (S t) L B) as P.
 refine (ends _ _ _ _ _ P (proj1 E) Q _ (W t ltac:(lia)) X).
 intros r R. exact (NpcDeepLdIssue.maintained _ _ _ _ _ (DutEdge.previous _ _ _ _ P) R
  ltac:(intros k K;apply D;lia) ltac:(intros k K;apply G;lia) IH).
Qed.
Theorem fresh init env s j n : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIssue.fresh _ _ _ _ _ L N (reduce _ _ _ _ L N A)). Qed.
End NpcDeepLdFinish.
