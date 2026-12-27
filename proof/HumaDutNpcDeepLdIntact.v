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
From Huma Require Import HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutNpcDeepLdArmed HumaDutWbRobFall.
From Huma Require Import HumaDutNpcDeepLdArrival HumaDutLdOwnerWinner HumaDutRobDoneEnqueue HumaDutNpcDeepLdProtect HumaDutStqFastTypeQBClear.
Module NpcDeepLdIntact.
Import NpcDeepLdArrival NpcDeepLdArmed NpcDeepLdWindow WbRobRetained.
Definition intact env (s:nat->IFF) k i a:=DutTrace.signal (env a) reset_n_id 1 1 /\
 flag (fst(s a)) 89879=false /\ (flag (fst(s a)) 236994=true ->
 ~StqFastTypeQBTrace.tagged s (Nat.max (S k) a) (word (fst(s a)) 236989) k i).
Definition protected env s k t q:=
 forall i,RobEnqueue.active (fst(s k)) i -> LdOwnerHistory.dispatched (fst(s k)) q=LdOwnerOrigin.assigned (fst(s k)) i ->
 forall a,(k<=a<t)%nat -> intact env s k i a.
Lemma safe init env s t q k a: DutTrace.legal init env s t -> 0<=q<64 ->
 LdOwnerHistory.latest s t q=Some k -> protected env s k t q ->
 (k<=a<t)%nat -> (forall p,(k<p<a)%nat -> present s q p=true) ->
 running env s q a.
Proof.
 intros L Q Y M A W.
 destruct (LdOwnerWinner.recent _ _ _ _ _ _ L Q Y) as [r [V _]].
 destruct (proj1 (LdOwnerHistory.most_recent _ _ _ _) Y) as (K&D&P).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 destruct (NpcDeepLdBrPush.dispatch _ _ H _ _ Q V) as (i&I&J&E).
 destruct (M _ I J _ A) as (R&F&T). split;[exact R|].
 pose proof (prefix _ _ _ _ a L ltac:(lia)) as U. destruct (Frame.at_edge _ _ _ _ U) as [g G].
 apply (NpcDeepLdProtect.safe _ _ G _ Q F). set (b:=word (fst(s a)) 236989). intro Z0. specialize (T Z0). fold b in T.
 pose proof (proj1 (PhysicalPc.get g _ G 236989 5 849 1017 ltac:(vm_compute;auto))) as B.
 fold b in B. change (0<=b<32) in B.
 destruct (Nat.eq_dec a k) as [->|X].
 - rewrite D,E,(StqFastTypeQBDispatch.chosen _ _ H _ _ (proj1 I) B).
   destruct (_ && _) eqn:Y0;[|reflexivity]. exfalso. apply T.
   rewrite andb_true_iff,negb_true_iff in Y0. split;[exact (proj1 Y0)|].
   intros p N. replace p with k by lia. exact (proj2 Y0).
 - rewrite (P a ltac:(lia)). destruct (Z.testbit _ _) eqn:B0;[|reflexivity].
   exfalso. apply T. rewrite Nat.max_r by lia.
   exact (NpcDeepLdProtect.back init env s q k a i b U Q (proj1 I) B ltac:(lia) D E
      ltac:(intros p G0;split;[apply P;lia|apply W;lia]) B0).
Qed.
Definition local env s j:=
 (forall t,(0<t<j)%nat -> forall q,0<=q<64 ->
 request env s t q -> exists k,LdOwnerHistory.latest s t q=Some k /\
 NpcDeepLdState.busy (fst(s k)) q=false /\ protected env s k t q /\
 (forall a,(k<a<t)%nat -> ~request env s a q)) /\
 forall t,(0<t<j)%nat -> let st:=fst(s t) in forall q,0<=q<64 ->
 forall n,LdOwnerRead.index st q=Z.of_nat n -> present s q t=true ->
 pushed s q t=false -> WbRobTransition.clears s t n -> ~WbRobFall.int_hit st n.

Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdArrival.local env s j.
Proof.
 intros L [U B]. split;[|exact B]. assert (S0:forall t,(0<t<j)%nat -> forall q,0<=q<64 -> request env s t q -> issued env s t q).
 { intros t. induction t using lt_wf_ind. intros T q Q A.
 destruct (U _ T _ Q A) as (k&Y&V&M&N).
 
 pose proof (prefix _ _ _ _ t L ltac:(lia)) as Lt.
 destruct (proj1 (LdOwnerHistory.most_recent _ _ _ _) Y) as (K&D&P).
 assert (R:running env s q k) by (exact (safe init env s t q k k Lt Q Y M ltac:(lia) ltac:(intros;lia))).
 pose proof (started _ _ _ _ _ _ L R) as W.
 assert (F:quiet s q k=true).
 { unfold quiet. destruct (ExLoadAgUpdate.accepted (fst(s k)) q) eqn:E;[|reflexivity].
   pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
   assert (I:issued env s k q).
   { exact (H k K ltac:(lia) q Q (prior _ _ _ _ _ Lk Q W E)). }
   pose proof (proj1 (aligned _ _ _ _ _ Lk Q I)) as X. congruence. }
 assert (Build:forall p,(k<p<=t)%nat -> (forall m,(k<=m<p)%nat -> running env s q m) -> issued env s p q).
 { intros p X R0. exists k. split;[|exact (conj V R0)]. split;[lia|]. split;[exact F|]. split;[exact D|].
   intros m D0. split;[|apply P;lia]. unfold quiet.
   destruct (ExLoadAgUpdate.accepted (fst(s m)) q) eqn:E;[|reflexivity].
   exfalso. exact (N m ltac:(lia) (prior _ _ _ _ _ (prefix _ _ _ _ m L ltac:(lia)) Q ltac:(lia) E)). }
 apply Build;[lia|].
 intros a. induction a using lt_wf_ind. intros G. apply (safe _ _ _ _ _ _ _ Lt Q Y M G).
 intros p X. pose proof (prefix _ _ _ _ p L ltac:(lia)) as Pp.
 exact (proj1 (aligned _ _ _ _ _ Pp Q (Build p ltac:(lia) ltac:(intros;apply H0;lia)))). }
 intros t T q Q A. destruct (S0 _ T _ Q A) as (k&(D&_&Y&Z0)&V&R).
 destruct (U _ T _ Q A) as (b&Yb&_&_&N).
 assert (E:LdOwnerHistory.latest s t q=Some k).
 { apply LdOwnerHistory.most_recent. split;[exact D|]. split;[exact Y|intros;apply Z0;lia]. }
 rewrite E in Yb. injection Yb as B0. subst b. exists k. auto.
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdArrival.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIntact.
