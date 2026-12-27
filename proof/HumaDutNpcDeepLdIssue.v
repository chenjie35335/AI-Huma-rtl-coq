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
From Huma Require Import HumaDutNpcDeepLdSeed HumaDutNpcDeepLdRetire HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutStqFastTypeQBUnited.
Module NpcDeepLdIssue.
Import NpcDeepLdWindow WbRobRetained NpcDeepLdFlow.
(* An integer or memory completion for a waiting ROB owner must not leave
   its original LDQ slot live. Restrict to the actual first G0 transition. *)
Definition ends (s:nat->IFF) t q :=
 forall n, LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 present s q t=true -> pushed s q t=false ->
 WbRobTransition.clears s t n -> WbRobTransition.causes (fst(s t)) n ->
 present s q (S t)=false.
Definition local (s:nat->IFF) j:=
 forall t,(0<t<j)%nat -> forall q,0<=q<64 -> ends s t q /\ occupied (fst(s t)) q.
Lemma normal init env s t q:
 DutTrace.legal init env s (S t) -> (0<t)%nat -> 0<=q<64 -> active s t q ->
 local s t -> present s q t=true -> present s q (S t)=true ->
 forall x, 0<=x<Done.count (fst(s t)) ->
 RobProgress.address (fst(s t)) x=Z.of_nat (Z.to_nat (LdOwnerRead.index (fst(s t)) q)) ->
 RobOccupancy.used (fst(s t))<=x.
Proof.
 intros L T Q O I B C x X A.
 set (n:=Z.to_nat (LdOwnerRead.index (fst(s t)) q)) in *.
 destruct (Z.le_gt_cases (RobOccupancy.used (fst(s t))) x) as [Y|Y];[exact Y|exfalso].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (NpcDeepLdRetire.ready _ _ _ _ n x P T (NpcDeepLdFlush.clear _ _ _ _ _ L Q C) ltac:(lia) A) as F.
 assert (R:LdOwnerRead.index (fst(s t)) q=Z.of_nat n).
 { unfold n. rewrite Z2Nat.id;[reflexivity|]. unfold LdOwnerRead.index. apply Z.mod_pos_bound;lia. }
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q O B R) as (k&W&V&U).
 destruct (NpcDeepLdSeed.executed _ _ _ _ _ _ _ P Q W R ltac:(intros p M;apply U;lia) F)
   as (a&M&D&J&_).
 pose proof (f_equal (@fst Z Z) (older _ _ _ _ _ _ a P Q W ltac:(lia))) as G.
 change (LdOwnerRead.index (fst(s a)) q=LdOwnerRead.index (fst(s t)) q) in G.
 rewrite R in G.
 pose proof (proj2 (proj2 (proj2 W)) a M) as [Z0 Z1].
 assert (H:present s q a=true).
 { destruct a as [|a];[lia|]. destruct (Nat.eq_dec a k) as [->|E];[exact (proj1 (proj2 W))|].
   exact (proj1 (proj2 (proj2 (proj2 W)) a ltac:(lia))). }
 unfold run in Z0. rewrite (proj1 (I a ltac:(lia) q Q) n G H Z1 D J) in Z0. discriminate.
Qed.
Lemma maintained init env s j q: DutTrace.legal init env s j -> 0<=q<64 ->
 RobHistory.redirects env s j -> StqFastTypeQBUnited.grants env s j ->
 local s j -> active s j q.
Proof.
 induction j as [|j IH];intros L Q D G A;[intros t T;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (A0:local s j) by (intros t T;apply A;lia).
 specialize (IH P Q ltac:(intros t T;apply D;lia) ltac:(intros t T;apply G;lia) A0).
 intros t T. destruct (Nat.eq_dec t j) as [->|E];[|exact (IH t ltac:(lia))].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (A j T q Q) as [_ O].
 pose proof (keeps _ _ _ _ _ L Q O (NpcDeepLdBound.response _ _ H _ Q)) as R.
 split;[exact R|]. split;[exact (NpcDeepLdFlush.clear _ _ _ _ _ L Q)|].
 intros B N x X U. destruct (flag (fst(s j)) 57664) eqn:F.
 - exact (NpcDeepLdBrLive.recover _ _ _ _ _ L (proj1 T) Q D (G j T) IH (R B N) B N F x X U).
 - exact (normal _ _ _ _ _ L (proj1 T) Q IH A0 (R B N) B x X U).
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
End NpcDeepLdIssue.
