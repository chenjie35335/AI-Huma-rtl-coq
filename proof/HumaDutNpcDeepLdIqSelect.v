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
 HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqCompare HumaDutNpcDeepLdIqRoute.
Module NpcDeepLdIqSelect.
Import Stq StqWrite StqUpdate NpcDeepLdIqRank NpcDeepLdIqCompare.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma truncated i : (i<8)%nat -> good d st 3 (arg i) (rank st i).
Proof.
 intro I. destruct (NpcDeepLdIqRank.valid i 7 I ltac:(lia)) as [_ D].
 assert (K:member (row_at cells) (acc i 7) 4).
 { unfold member. unfold drives in D. cbv zeta in D. rewrite D. split;reflexivity. }
 destruct (fragment d st H _ 4 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K) as [_ V].
 assert (R:0<=rank st i<8) by (unfold rank;pose proof (RobTally.range (req st) i);lia).
 unfold grab in V. rewrite (Stq.result d st H _ _ _ _ D (proj2 (total d st H i I))),
    cut_zero,(Z.mod_small (rank st i) (2^3) R) in V by lia. exact (conj R V).
Qed.
Lemma compare a x j q :
  drives q 1 (match j with O=>VExprUniOp VUniNot a
                       | S _=>VExprBinOp VBinEq a (RV.lit 3 (Z.of_nat j)) end) ->
 (j<6)%nat -> good d st 3 a x -> PhysicalGuard.read d st (id q) (x=?Z.of_nat j).
Proof.
 intros T J [X E]. apply (compute _ _ H _ _ _ _ _ _ T).
 destruct j;unfold ev,RV.resize,RV.cast;cbn [evalExpr sfbits];unfold ev in E;rewrite E.
 - change (value 1 (Z.land ((Z.b2z ((x mod 2^3) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (x =? 0); reflexivity.
 - set (c:=Z.of_nat (S j)).
   change (value 1 (Z.land ((Z.b2z ((x mod 2^3) =? (c mod 2^3)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? c))).
   rewrite (Z.mod_small _ _ X), (Z.mod_small c (2^3) ltac:(unfold c;lia)). destruct (x =? c); reflexivity.
Qed.
Lemma enabled i j : (i<8)%nat -> (j<6)%nat ->
 flag_of st (out i j) = (flag_of st (act i) && (rank st i=?Z.of_nat j)).
Proof.
 intros I J. destruct (validated i j I J) as (V&A&B).
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ A
   (flagbit _ _ H _ V) (compare (arg i) _ j _ B J (truncated _ I)))).
Qed.
Lemma owns m j : (m<8)%nat -> (j<6)%nat ->
 (forall i, (i<7)%nat -> flag_of st (act i)=true -> req st i=true) ->
 flag_of st (act m)=true -> rank st m=Z.of_nat j -> NpcDeepLdIqRoute.owns st m j.
Proof.
 intros M J A E K. apply unpack;[exact J|]. intros i I. rewrite enabled by lia.
 destruct (Nat.eqb_spec m i) as [<-|N];[rewrite E,K,Z.eqb_refl;reflexivity|].
 destruct (flag_of st (act i)) eqn:F;[|reflexivity]. rewrite andb_true_l.
 apply Z.eqb_neq. rewrite <- K. unfold rank. destruct (Nat.lt_ge_cases i m).
 - pose proof (RobEnqueue.ordered (req st) i m ltac:(lia) (A i ltac:(lia) F)). lia.
 - pose proof (RobEnqueue.ordered (req st) m i ltac:(lia) (A m ltac:(lia) E)). lia.
Qed.
End Logic.
End NpcDeepLdIqSelect.
