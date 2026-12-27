From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepBackLeast HumaDutNpcDeepPickOneHot HumaDutNpcDeepIqHistory HumaDutNpcDeepIqLayout HumaDutRobDoneExecute.
From Huma Require Import HumaDutNpcDeepBackGrant HumaDutNpcDeepIqStage.
From Huma Require Import HumaDutNpcDeepBackReady HumaDutNpcDeepBackFf HumaDutNpcDeepBackRead HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch HumaDutNpcNextOrigin.
From Huma Require Import HumaDutNpcDeepPickOrder HumaDutNpcDeepPickExclusive HumaDutNpcDeepIqActive HumaDutNpcDeepPickSelect HumaDutNpcDeepPickRequest HumaDutRobDoneSend.
From Huma Require Import HumaDutNpcDeepBackActive HumaDutNpcDeepPickAssignment.
From Huma Require Import HumaDutNpcDeepBackId HumaDutNpcDeepBackKeep HumaDutNpcDeepBackHistory HumaDutNpcDeepBackDispatch HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqTree HumaDutGprOpIqPacket HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutNpcDeepBackTag HumaDutNpcDeepPickCircuit HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutNpcDeepFlow HumaDutNpcNextExpect.
Module NpcDeepLifeGiven.
Import NpcDeepBackTag MatchExtract NpcDeepIqLayout NpcDeepIqStage NpcDeepIqHistory NpcDeepBackId NpcDeepIqTree.
Lemma unpack st m j : NpcDeepIqRoute.owns st m j ->
 forall i,(i<8)%nat -> StqWrite.flag_of st (NpcDeepPickCompare.out i j)=Nat.eqb m i.
Proof.
 intros [J T] i I.
 set (v:=fun k=>StqWrite.flag_of st (NpcDeepPickCompare.out k j)=Nat.eqb m k).
 assert (B0:((((((v 0%nat /\ v 1%nat) /\ v 2%nat) /\ v 3%nat) /\ v 4%nat) /\ v 5%nat) /\ v 6%nat) /\ v 7%nat).
 { unfold v. do 5 (destruct j;[exact T|]);lia. }
 destruct B0 as [[[[[[[A B] C] D] E] F] G] H].
 (destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];[exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|lia]).
Qed.
Definition branch st m :=
 NpcNextExpect.control (pick st 5 (MatchDispatch.f21 (WbRobEnqueue.lane m)))=true.
Lemma fire d st m j : observed d st -> RobEnqueue.active st m ->
 NpcDeepIqRoute.owns st m j -> branch st m.
Proof.
 intros H [M X] O. pose proof (unpack _ _ _ O m M) as A.
 rewrite Nat.eqb_refl,(NpcDeepPickSelect.enabled _ _ H _ _ M (proj1 O)),
   (NpcDeepPickRequest.active _ _ H _ M), (NpcDeepPickCircuit.requested _ _ _ H M),!andb_true_iff in A.
 destruct A as [[_ F] _].
 set (p:=MatchDispatch.f21 (WbRobEnqueue.lane m)).
 assert (T:proper 5 p /\ NpcDeepFlow.rb NpcDeepFlow.Kind st m=StqWrite.cut (pick st 5 p) 0 5).
 { unfold p. do 8 (destruct m;[split;[vm_compute;auto|reflexivity]|]);lia. }
 rewrite (proj2 T),StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (good_tap d st H 5 p ltac:(lia) (proj1 T)))) in F by lia.
 exact F.
Qed.
Theorem issued init env s k l :
 DutTrace.legal init env s k -> (0<k)%nat -> flag (fst(s k)) (RobExecute.issued l)=true ->
 exists t m, (exists i, bound s t k i /\ active (fst(s(S t))) i=true /\ pick (fst(s k)) 1 (take (idx l) i)=1) /\ NpcDeepPickAssignment.path s t m k l /\
  branch (fst (s (S t))) m /\ RobEnqueue.active (fst (s (S t))) m /\
  RobIssueData.source (fst(s k)) l=RobDispatch.index (fst (s (S t))) m.
Proof.
 intros L K S0.
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 destruct (NpcDeepBackGrant.selected e _ l J S0) as (i&I&A).
 pose proof (NpcDeepBackRead.current e _ l i J I A) as Y.
 destruct (NpcDeepBackHistory.history _ _ _ _ _ L K I Y) as (t&B&F&R).
 pose proof (proj1 B) as T.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S t)) L T) as U.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ U)) as [d H].
 destruct (NpcDeepBackActive.allocation _ _ _ H I F) as (p&P&W&V).
 destruct (NpcDeepBackDispatch.recover _ _ _ H P V) as (m&M&O&E).
 exists t,m. split;[exists i;exact (conj B (conj F A))|]. split.
 - exists i. exact (conj B (conj (eq_ind p (fun x=>pick (fst(s(S t))) 1 (put i x)=1) W _ E) A)).
 - split;[exact (fire _ _ _ _ H M O)|]. split;[exact M|].
   pose proof (NpcDeepBackKeep.step _ _ _ _ _ U I (R (S t) ltac:(lia)) Rob) as C.
   rewrite F in C. unfold fresh in C.
   rewrite (NpcDeepIqWrite.write _ _ _ _ H I (NpcDeepPickOrder.selected _ _ H i p I P W)) in C.
   rewrite (port_eq _ P),(NpcDeepIqRoute.forwarded _ _ H _ _ (proj1 M) O) in C.
   cbn [start width] in C. rewrite GprOpIqPacket.low in C by lia.
   rewrite (extract _ _ 19 7 _ _ (well_bus _ (proj1 M)) ltac:(lia) ltac:(lia)
    ltac:(rewrite (proj1 (wires _ (proj1 M)));lia) (tag _ (proj1 M))) in C.
   unfold cut in C. rewrite StqWrite.cut_zero in C by lia.
   unfold RobIssueData.source.
   rewrite (showChannel l),(NpcDeepIqRead.read _ _ _ _ J (idxBound l)
     (NpcDeepPickOneHot.selected _ _ _ _ J (idxBound l) I A)).
   exact (eq_trans (stable _ _ _ _ _ _ L B R) C).
Qed.
End NpcDeepLifeGiven.
