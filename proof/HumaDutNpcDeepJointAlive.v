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
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcNextRead HumaDutNpcNextTable
 HumaDutNpcNextStage HumaDutNpcNextCapture HumaDutNpcNextReplay HumaDutNpcNextPorts
 HumaDutNpcNextPending HumaDutPrfEdge HumaDutRobDonePhysical HumaDutRobDoneProgress HumaDutStq HumaDutNpc.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextControl
 HumaDutPclenDecode HumaDutLoadHistory HumaDutSeqTotal HumaDutSeqCompare.
From Huma Require Import HumaDutNpcDeepDecision HumaDutPclenQueue HumaDutMatchReplay HumaDutMatchRobPath
 HumaDutPclenSharedNext HumaDutModeNextPolicy HumaDutChecker HumaDutNoWrite HumaDutFetchLine HumaDutRdStep
 HumaDutIrqExact HumaDutIrqPolicy HumaDutSlotsBank0 HumaDutCapture0 HumaDutEdgeRetire HumaDutMemStep HumaDutLdEnable HumaDutRedirect.
From Huma Require Import HumaDutNpcDeepPulse HumaDutNpcDeepQuiet HumaDutNpcDeepQueue.
From Huma Require Import HumaDutNpcDeepProtect.
From Huma Require Import HumaDutNpcDeepAgree HumaDutNpcDeepExposed.
From Huma Require Import HumaDutNpcDeepFtq HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutStqFastTypeLink.
From Huma Require Import HumaDutNpcDeepDispatch HumaDutNpcDeepIqTag HumaDutNpcDeepIqTagCert HumaDutNpcDeepIqPull HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLatest HumaDutNpcDeepStable HumaDutMatchFtqRead HumaDutGprOrigin HumaDutRobDonePhysical HumaDutNpcDeepInverse HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepIqNext HumaDutNpcDeepSrcIssue.
From Huma Require Import HumaDutNpcDeepSrcNext HumaDutNpcDeepPickAssignment HumaDutWbRobLatest
 HumaDutRobDonePort HumaDutMatchRobPath HumaDutNpcDeepFlow.
From Huma Require Import HumaDutNpcDeepBackTag HumaDutNpcDeepIqStage HumaDutNpcDeepIqLayout HumaDutNpcDeepIqActive HumaDutNpcDeepPickOrder HumaDutNpcDeepPickUnique HumaDutNpcDeepPickCapacity HumaDutNpcDeepPickCircuit
 HumaDutWbRobEnqueue HumaDutWbRobEdge HumaDutRobDoneDispatch HumaDutRobDoneEnqueue HumaDutMatchPipeEdge HumaDutNpcDeepPickNext.
From Huma Require Import HumaDutNpcDeepBackOwner HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeRow
 HumaDutNpcDeepBackRead HumaDutNpcDeepLifeBudget HumaDutNpcDeepLifeShort.
From Huma Require Import HumaDutNpcDeepLifeCarry HumaDutNpcDeepLifeGiven.
From Huma Require Import HumaDutNpcDeepEpochOnce HumaDutNpcDeepEpochPut HumaDutNpcDeepPickRequest
 HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeArrival HumaDutNpcNextPort HumaDutNpcNextPacket HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepEpochUnique.
From Huma Require Import HumaDutNpcDeepEpochEarlier HumaDutNpcDeepLifeAllocate HumaDutNpcNextDispatch HumaDutNpcNextExpect HumaDutRobDoneRecovery HumaDutRobDoneHistory HumaDutRobDoneSurvival HumaDutStateNextLocal HumaDutStqFastTypeQBranch.
From Huma Require Import HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRing HumaDutStqFastTypeQAck HumaDutStqFastTypeQFall HumaDutNpcNextCarry HumaDutNpcNextGates HumaDutNpcNextLowTable HumaDutStqFastTypeQIdentity.
From Huma Require Import HumaDutNpcDeepJointSilent HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutWbRobOrigin HumaDutMatchMux.
From Huma Require Import HumaDutNpcDeepJointKind HumaDutRobDoneSurvivor.
Module NpcDeepJointAlive.
Import NpcDeepLifeWindow NpcDeepLifeWait WbRobRetained NpcDeepEpochEarlier NpcNextDispatch.
Definition windows env (s:nat->IFF) k :=
 forall t,(0<t<=k)%nat -> DutTrace.signal (env t) reset_n_id 1 1 ->
 StqFastTypeQRWindow.window (fst(s t)).
Theorem through init env s t k n m l :
 DutTrace.legal init env s (S k) -> (S t<k)%nat -> (n<128)%nat ->
 WbRobEnqueue.targets (fst(s(S t))) n m -> NpcDeepLifeGiven.branch (fst(s(S t))) m ->
 NpcDeepPickAssignment.path s t m k l ->
 (forall q,(S t<=q<k)%nat -> running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 history s n (S t) k -> windows env s k ->
 (forall q,(S t<q<k)%nat -> unallocated s (S(S t)) q n -> survives (fst(s q)) n) ->
 RobRecover.live (fst(s k)) n /\ unallocated s (S(S t)) (S k) n.
Proof.
 intros L T N V E D R K H W Guard.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d G].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ G N V)) as Z.
 assert (Y:forall q,(S t<q<=k)%nat ->
  RobRecover.live (fst(s q)) n /\ unallocated s (S(S t)) q n /\
  ((q<k)%nat -> waiting (fst(s q)) n=true)).
 { induction q as [|q IH];intros Q;[lia|].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as P.
   destruct (Nat.eq_dec (S t) q) as [<-|B].
   - split;[exact (inserted _ _ _ _ _ P (R (S t) ltac:(lia)) N Z)|].
     split;[intros p X;lia|]. intros _.
     exact (NpcDeepLifeAllocate.allocate _ _ _ _ _ _ P N (R (S t) ltac:(lia)) V E).
   - destruct (IH ltac:(lia)) as (Alive & U & Wait). specialize (Wait ltac:(lia)).
     pose proof (occupied _ _ _ _ _ P ltac:(lia) Alive N) as A.
     split.
     + refine (advance _ _ _ _ _ P (R q ltac:(lia)) Alive
        (retained _ _ _ _ _ P (R q ltac:(lia)) _ (Guard q ltac:(lia) U) _)).
       * destruct (Nat.eq_dec (S q) k) as [->|B0];[exact K|exact (proj1 (R (S q) ltac:(lia)))].
       * unfold waiting in Wait. intros X. rewrite X in Wait. discriminate.
     + split.
       * intros p Q0. destruct (Nat.eq_dec p q) as [->|B0];[exact A|apply U;lia].
       * intros J. refine (NpcDeepLifeCarry.step _ _ _ _ _ P N (R q ltac:(lia)) A Wait _).
         split.
         -- destruct q as [|p];[lia|].
            assert (M:forall b, NpcNextPort.hit (fst(s(S p))) b (Z.of_nat n)=false).
            { intros b. destruct (NpcNextPort.hit (fst(s(S p))) b (Z.of_nat n)) eqn:X;[exfalso|reflexivity].
              pose proof (H p b ltac:(lia) X) as O.
              destruct (launch _ _ _ n p b (DutEdge.previous _ _ _ _ P) X) as (_&_&F&_).
              exact (NpcDeepEpochUnique.exclude init env s n t m k l p b
                (DutEdge.previous _ _ _ _ L) N ltac:(lia) V E D U F O). }
            exact (conj (M true) (M false)).
         -- pose proof (DutEdge.previous _ _ _ _ P) as B0.
            exact (NpcDeepJointSilent.silent _ _ _ _ _ B0 ltac:(lia) N
              (W q ltac:(lia) (power _ _ _ _ B0 (proj1 (R q ltac:(lia)))))
              (NpcDeepJointKind.retained init env s (S t) q n m B0 ltac:(lia) N V E
                ltac:(intros;apply R;lia) U)). }
 destruct (Y k ltac:(lia)) as [A [U _]]. split;[exact A|].
 intros q Q. destruct (Nat.eq_dec q k) as [->|B];[exact (occupied _ _ _ _ _ L ltac:(lia) A N)|apply U;lia].
Qed.
End NpcDeepJointAlive.
