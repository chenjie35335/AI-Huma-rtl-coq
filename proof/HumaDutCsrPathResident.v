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
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
Module CsrPathResident.
Import WbRobRetained CsrPathRowHistory.
Definition head (s:nat->IFF) q n :=
 RobCursor.head (fst(s q))=Z.of_nat n /\ 0<Done.count (fst(s q)) /\
 StqWrite.cut (GprOrigin.replay s q n) 109 5=7.
Lemma selected init env s q n :
 DutTrace.legal init env s q -> head s q n -> RobFlags.kind (fst(s q)) O=7.
Proof.
 intros L [X [Y K]]. destruct q as [|q];[discriminate|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as C.
 pose proof (RobPhysical.read _ _ O H C ltac:(lia)) as R.
 set (st:=fst(s(S q))) in *.
 assert (N:RobPhysical.index st O=n).
 { unfold RobPhysical.index,RobPort.address. rewrite Z.add_0_r,(Z.mod_small _ _ (proj1 C)),X,Nat2Z.id. reflexivity. }
 pose proof (proj1 (RobPort.coordinates st O C ltac:(lia))) as I. change (RobPhysical.index st O<128)%nat in I. rewrite N in I.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (J:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 rewrite N in R. pose proof (proj1 (SqNextFields.fields _ _ H _ _ _ B J R)) as W.
 pose proof (StqFastTypeLink.selected _ _ _ _ O L ltac:(lia)) as A.
 change (fst (SqNextReplay.replay s (S q) (RobPhysical.index st O mod 8) (RobPhysical.index st O/8))=
   StqFastTypeLink.kind (GprOrigin.replay s (S q) (RobPhysical.index st O))) in A.
 rewrite N in A.
 rewrite (SqNextReplay.history _ _ _ _ _ _ L B J) in A.
 exact (eq_trans W (eq_trans A K)).
Qed.
Lemma stall init env s q n :
 DutTrace.legal init env s (S q) -> running env s q -> MatchDecodeBus.powered (env (S q))=true ->
 head s q n -> RobSpan.count (fst(s q))=O.
Proof.
 intros L [P [R _]] Q C.
 destruct (Nat.eq_dec (RobSpan.count (fst(s q))) O);[assumption|exfalso].
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 assert (E:Priority.event (env q) (env (S q)) (fst (s q)) O).
 { split;[exact (NpcDeepLifeWait.power _ _ _ _ L Q)|].
   split;[exact (NpcDeepLifeWait.power _ _ _ _ U P)|].
   apply (proj2 (proj2 (RobSpan.spec _ _ H) O)). lia. }
 pose proof (CsrPathHead.event _ _ _ _ O L ltac:(lia) E (selected _ _ _ _ _ U C)) as G.
 rewrite R in G. destruct G as [_ [A _]]. discriminate.
Qed.
Lemma active init env s q n :
 DutTrace.legal init env s (S q) -> (0<q)%nat -> (n<128)%nat -> head s q n ->
 WbRobEdge.replaced (fst(s q)) n=false.
Proof.
 intros L Q N [X [Y _]].
 refine (NpcDeepLifeWindow.occupied _ _ _ _ _ L Q _ N). exists 0. split;[lia|].
 unfold RobProgress.address. rewrite Z.add_0_r,X,Z.mod_small by lia. reflexivity.
Qed.
Lemma advance init env s q n :
 DutTrace.legal init env s (S q) -> (0<q)%nat -> (n<128)%nat ->
 running env s q -> MatchDecodeBus.powered (env (S q))=true ->
 head s q n -> head s (S q) n.
Proof.
 intros L Q N R P C. pose proof (active _ _ _ _ _ L Q N C) as A.
 pose proof (stall _ _ _ _ _ L R P C) as M.
 destruct R as [X [F Z0]]. destruct C as (D&B&K).
 destruct (NpcDeepLifeWindow.next _ _ _ _ L (conj X F)) as (_&U&W&V).
 split.
 - rewrite W. unfold RobHeadStep.moved. rewrite M,D. cbn [Z.of_nat].
   rewrite Z.add_0_r,Z.mod_small by lia. reflexivity.
 - split.
   + rewrite V. destruct (flag (fst(s q)) 57664);[|unfold RobOccupancy.used;rewrite M;unfold RobCapacity.bounded in U;cbn [Z.of_nat];rewrite Z.sub_0_r;exact (Z.add_pos_nonneg _ _ B (proj1 (proj1 (proj2 (proj2 U)))))].
     unfold RobRecover.offset. pose proof (Z.mod_pos_bound (RobRecover.redirect (fst(s q))-RobCursor.head (fst(s q))) 128 ltac:(lia));lia.
   + destruct q;[lia|]. cbn [GprOrigin.replay]. rewrite Z0,A. exact K.
Qed.
End CsrPathResident.
