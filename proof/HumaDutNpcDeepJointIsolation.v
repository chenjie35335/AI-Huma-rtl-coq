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
From Huma Require Import HumaDutNpcDeepJointAlive.
From Huma Require Import HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutNpcNextOther HumaDutNpcDeepPulse HumaDutSqNextReplay HumaDutNpcDeepEpochNext.
From Huma Require Import HumaDutNpcDeepJointOther.
Module NpcDeepJointIsolation.
Import NpcNextDispatch NpcNextExpect WbRobRetained.
Definition partial (s:nat->IFF) j n :=
 forall m,(m<j)%nat -> unallocated s m j n ->
 (forall p,(m<=p<j)%nat -> NpcNextPending.misses (fst(s p)) n) ->
 NpcNextOrigin.origin s m n<>None ->
 NpcDeepJointOther.writers (fst(s m)) n=false.
Lemma backwards init env s j n m :
 DutTrace.legal init env s j -> (n<128)%nat -> (m<=j)%nat ->
 unallocated s m j n -> control (ty (fst(s j)) n)=true ->
 control (ty (fst(s m)) n)=true.
Proof.
 intros L N J. induction J as [|j J IH];[auto|].
 intros U C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (IH P ltac:(intros p W;apply U;lia)).
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
 change (ty (fst(s(S j))) n = SqNextUpdate.next (fst(s j)) (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty (fst(s j)) n mod 32)) in Y.
 rewrite Y in C. unfold SqNextUpdate.next in C.
 rewrite (NpcNextLife.fire _ _ N),(U j ltac:(lia)) in C.
 destruct (SqNextUpdate.running (fst(s j)));[|discriminate].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (Z.mod_small _ _ (NpcNextPending.range _ _ _ H N)) in C. exact C.
Qed.
Theorem isolated init env s j i :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let n:=RobPhysical.index old i in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
 NpcDeepJointAlive.windows env s j ->
 partial s j n -> NpcDeepExposed.isolated s j n.
Proof.
 intros L old n E C W A m M U Y.
 pose proof (NpcNextLife.active _ _ _ _ _ _ L E C U m ltac:(lia)) as R.
 assert (J:(0<m)%nat).
 { destruct m;[|lia]. destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z). }
 destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ D]]].
 pose proof (proj1 (D i ltac:(lia))) as N. fold n in N.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as K.
 change (Npc.ty old i = fst (SqNextReplay.replay s j (n mod 8) (n/8))) in K.
 rewrite (SqNextReplay.history _ _ _ _ (n mod 8) (n/8) P
   ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;[lia|exact N])) in K.
 change (Npc.ty old i = ty old n) in K.
 change (control (Npc.ty old i) = true) in C. rewrite K in C.
 pose proof (NpcDeepJointSilent.silent _ _ _ _ _ (prefix _ _ _ _ m P ltac:(lia)) J N
   (W m ltac:(lia) R)
   (NpcDeepJointSilent.exact_type _ _ (backwards _ _ _ _ _ m P N ltac:(lia) U C))) as S0.
 destruct (NpcNextOrigin.origin s m n) eqn:O;[|exact S0].
 exact (NpcDeepJointOther.left _ _ S0 (A m M U Y ltac:(congruence))).
Qed.
End NpcDeepJointIsolation.
