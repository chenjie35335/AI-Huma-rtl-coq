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
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
From Huma Require Import HumaDutNpcDeepLdPickRoute HumaDutNpcDeepLdWrite HumaDutNpcDeepLdDirect.
Module NpcDeepLdBound.
Import ReadZero NpcDeepLdMask ExLoadQueue NpcDeepLdPickRoute.
Definition connected_out c x xs :=
 drives (fire c) 1 (VExprBinOp VBinLOr (op (live_in (data c))) (op (avail x))) /\
 id (other (data c)) = id (target x) /\ In (x::xs) [p0;p1;p2;p3].
Lemma outputs c:In c ports -> exists x xs,connected_out c x xs.
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]].
 - exists (hd (Arm O (fire c0) (ExLoadQueue.ready (data c0)) (fire c0) (fire c0)) p0), (tl p0).
   split;[vm_compute;reflexivity|]. split;[reflexivity|now left].
 - exists (hd (Arm O (fire c0) (ExLoadQueue.ready (data c0)) (fire c0) (fire c0)) p1), (tl p1).
   split;[vm_compute;reflexivity|]. split;[reflexivity|right;now left].
 - exists (hd (Arm O (fire c0) (ExLoadQueue.ready (data c0)) (fire c0) (fire c0)) p2), (tl p2).
   split;[vm_compute;reflexivity|]. split;[reflexivity|right;right;now left].
 - exists (hd (Arm O (fire c0) (ExLoadQueue.ready (data c0)) (fire c0) (fire c0)) p3), (tl p3).
   split;[vm_compute;reflexivity|]. split;[reflexivity|right;right;right;now left].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma route c:In c ports -> flag st (id (fire c))=true ->
 NpcDeepLdAg.sent st (address st (data c))=true.
Proof.
 intros I A. unfold address. destruct (flag st (id (live_in (data c)))) eqn:F.
 - exact (NpcDeepLdDirect.direct _ _ H c I F).
 - destruct (outputs _ I) as (x&xs&U&X&W).
   pose proof (proj1 (Forall_forall _ _) NpcDeepLdPickRoute.cert _ W) as Y.
   destruct (chooses _ _ H _ Y) as (_&_&K).
   pose proof (proj1 (Forall_forall _ _) all _ I) as (_&V&_).
   destruct Y as (_&_&_&Z0&_).
   rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U
    (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ Z0)))),F in A.
   rewrite X. apply K. apply Z.eqb_eq. exact A.
Qed.
Theorem response q : 0<=q<64 -> NpcDeepLdFlow.response st q.
Proof.
 intros Q A. rewrite (NpcDeepLdWrite.actual d st H q Q) in A.
 apply existsb_exists in A. destruct A as [c [I M]].
 unfold matched in M. rewrite andb_true_iff,Z.eqb_eq in M.
 destruct M as [F <-]. exact (route _ I F).
Qed.
End Circuit.
End NpcDeepLdBound.
