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
From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdAg HumaDutNpcDeepLdControl
 HumaDutNpcDeepLdWrite HumaDutNpcDeepLdPacket HumaDutNpcDeepLdDefer.
Module NpcDeepLdArmed.
Import NpcDeepLdState NpcDeepLdKeep NpcDeepLdWindow WbRobRetained ReadZero NpcBankCheck.
Lemma step init env s k q :
 DutTrace.legal init env s (S k) -> 0<=q<64 ->
 DutTrace.signal (env k) reset_n_id 1 1 ->
 state (fst(s(S k))) q=NpcDeepLdFlush.value_in (fst(s k)) q.
Proof.
 intros L B R. set (st:=fst(s k)).
 pose proof (proj1 (forallb_forall _ _) NpcDeepLdState.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold NpcDeepLdState.check in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff,Z.eqb_eq in W. destruct W as [[[X P] T] M].
 apply NpcDeepLdState.latch_ok in P. apply width_ok in T. apply drive_ok in M.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
 
 destruct (PhysicalPc.get _ _ G _ _ _ _ T) as [C D].
 pose proof (masked_value _ _ G _ 4 _ true _ M ltac:(lia) C
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) D) as Y.

 rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
 subst st. rewrite <- (NpcDeepLdFlush.forward _ _ G _ B). unfold state,word at 1.
 rewrite <-X,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)),Y. reflexivity.
Qed.
Definition quiet (s:nat->IFF) q t:= negb (ExLoadAgUpdate.accepted (fst(s t)) q).
Definition running env (s:nat->IFF) q t:= DutTrace.signal (env t) reset_n_id 1 1 /\
 NpcDeepLdFlush.killed (fst(s t)) q=false.
Definition issued env s t q:=exists k,
 PipelineOrigin.window (quiet s q) (pushed s q) t k /\
 busy (fst(s k)) q=false /\ (forall a,(k<=a<t)%nat -> running env s q a).
Lemma idle init env s k q:
 DutTrace.legal init env s (S k) -> 0<=q<64 -> running env s q k ->
 quiet s q k=true -> let st:=fst(s k) in 0<=state st q<2 ->
 state (fst(s(S k))) q=if pushed s q k then 1 else state st q.
Proof.
 intros L Q [B F] A st X. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 unfold quiet in A. apply negb_true_iff in A.
 assert (Y:NpcDeepLdAg.sent st q=false).
 { unfold NpcDeepLdAg.sent,busy. unfold state in X.
   destruct (Z.eq_dec (word st (LdOwnerRead.ff q 24)) 0) as [Z0|Z0];[rewrite Z0;reflexivity|].
   replace (word st (LdOwnerRead.ff q 24)) with 1 by lia;reflexivity. }
 assert (D:writing st q=false).
 { destruct (writing st q) eqn:E;[|reflexivity]. rewrite (NpcDeepLdBound.response d st H q Q E) in Y. discriminate. }
 destruct (stable d st q H R Q X D A) as (P&E).
 assert (U:NpcDeepLdFlush.replay st q=false).
 { destruct (NpcDeepLdFlush.replay st q) eqn:G;[|reflexivity].
   pose proof (proj1 (NpcDeepLdFlush.replayed d st H q Q G)) as W. unfold state in X. lia. }
 rewrite (step _ _ _ _ _ L Q B). unfold NpcDeepLdFlush.value_in,pushed. fold st. fold st in F.
 rewrite U,(proj2 (proj2 (NpcDeepLdFlush.alive_reset d st H _ Q))),P,E,F. reflexivity.
Qed.
Theorem armed init env s t q: DutTrace.legal init env s t -> 0<=q<64 ->
 issued env s t q -> state (fst(s t)) q=1.
Proof.
 intros L Q (k&(T&A&C&U)&B&V).
 unfold busy in B. rewrite negb_false_iff,Z.eqb_eq in B.
 enough (J:forall p,(k<p<=t)%nat -> state (fst(s p)) q=1) by (apply J;lia).
 intro p. induction p as [|p IH];[lia|]. intro P.
 pose proof (idle _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) Q (V p ltac:(lia))) as H.
 destruct (Nat.eq_dec p k) as [->|F].
 - rewrite (H A ltac:(unfold state;lia)),C. reflexivity.
 - specialize (IH ltac:(lia)). destruct (U p ltac:(lia)) as [G J].
   now rewrite (H G ltac:(lia)),J,IH.
Qed.
Theorem aligned init env s t q: DutTrace.legal init env s t -> 0<=q<64 ->
 issued env s t q -> busy (fst(s t)) q=true /\ ~NpcDeepLdControl.selected (fst(s t)) q.
Proof.
 intros L Q R. pose proof (armed _ _ _ _ _ L Q R) as B. unfold state in B.
 split;[unfold busy;now rewrite B|]. intro A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcDeepLdWrite.delivered _ _ _ H Q (NpcDeepLdBound.response d _ H q Q) A) as X.
 unfold NpcDeepLdAg.sent,busy in X. rewrite B in X. discriminate.
Qed.
End NpcDeepLdArmed.
