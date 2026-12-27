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
From Huma Require Import HumaDutNpcDeepLdG0.
Module NpcDeepLdSeed.
Import NpcDeepLdWindow WbRobRetained LdOwnerHistory.
Lemma reset init env s k q: DutTrace.legal init env s (S k) -> 0<=q<64 ->
 present s q (S k)=true -> flag (fst(s k)) PhysicalGuard.running=true.
Proof.
 intros L Q P. destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A _]]].
 pose proof (proj2 (proj1 (NpcDeepLdState.step _ _ _ _ _ L Q P))) as X.
 pose proof (Retire.reset_path _ _ true H (eq_trans (A _ _ _ Retire.reset_row) X)) as V.
 unfold flag,word. rewrite (proj2 V). reflexivity.
Qed.
Lemma seeded init env s t q k n:
 DutTrace.legal init env s t -> 0<=q<64 -> span s q t k -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 WbRobTransition.waiting (fst(s(S k))) n.
Proof.
 intros L Q W T. pose proof (proj1 (allocation _ _ _ _ _ _ _ L Q W T)) as N.
 destruct (LdOwnerOrigin.recent _ _ _ _ _ _ L Q (recent _ _ _ _ W)) as [i [I [E [_ Y]]]].
 pose proof (prefix _ _ _ _ (S k) L (proj1 W)) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 destruct (LdOwnerUnique.unique _ _ H i I E) as [p U].
 destruct (LdOwnerUnique.selected_id _ _ H i p I ltac:(rewrite U;now left)) as [A [_ J]].
 pose proof (proj1 (LdOwnerUnique.at_rank _ _ H i p I ltac:(rewrite U;now left))) as R.
 unfold LdOwnerMatrixRead.vector in Y. rewrite U in Y. cbn [map fold_right] in Y. rewrite Z.lor_0_r,J in Y.
 assert (G:WbRobEnqueue.targets (fst(s k)) n (LdOwnerShift.ordinal p)).
 { split;[exact A|exact (eq_trans (f_equal fst (eq_sym Y)) T)]. }
 destruct (WbRobEnqueue.selected _ _ _ _ H N G) as [F C].
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ P (WbRobEdge.physical _ N)) as D.
 cbv zeta in D. unfold WbRobEdge.replaced in F.
 rewrite (reset _ _ _ _ _ P Q (proj1 (proj2 W))),F,(WbRobExpected.mux _ _ _ H N),C in D.
 unfold WbRobTransition.waiting. rewrite D. exact (NpcDeepLdG0.expect _ _ _ H (proj1 A) R).
Qed.
Theorem executed init env s t q k n:
 DutTrace.legal init env s t -> 0<=q<64 -> span s q t k -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 unallocated s (S k) t n -> WbRobEdge.ready (fst(s t)) n ->
 exists a,(k<a<t)%nat /\ WbRobTransition.clears s a n /\ WbRobTransition.causes (fst(s a)) n /\
   forall u,(k<u<t)%nat -> WbRobTransition.clears s u n -> u=a.
Proof.
 intros L Q W T U B. pose proof (proj1 (allocation _ _ _ _ _ _ _ L Q W T)) as N.
 exact (WbRobTransition.once _ _ _ _ _ _ L N (proj1 W) U
   (fun a M=>reset _ _ _ _ _ (prefix _ _ _ _ (S a) L (proj2 M)) Q (proj1 (proj2 (proj2 (proj2 W)) a M)))
   (seeded _ _ _ _ _ _ _ L Q W T) B).
Qed.
End NpcDeepLdSeed.
