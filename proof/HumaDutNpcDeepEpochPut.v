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
From Huma Require Import HumaDutNpcDeepIqLayout HumaDutGprIqMask HumaDutPtwNextOneHot
 HumaDutMatchFtqLogic HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepPickExclusive HumaDutNpcDeepPickOneHot HumaDutNpcDeepPickOrder.
Module NpcDeepEpochPut.
Import NpcDeepIqLayout GprIqMask MatchFtqBus NpcDeepPickExclusive.
Definition neg l:=nth l [(L 32778 518 135);(L 32785 528 123);(L 32791 551 255);(L 32798 577 507);(L 32804 621 1089)] (L 0 0 0).
Lemma cert l : (l<5)%nat -> NpcDeepPickOneHot.circuit (free l) (neg l) (mask l) (chosen l).
Proof. intro I. do 5 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<5)%nat ->
 let x:=word st (id (free l)) in
 word st (id (chosen l))=Z.land x ((-x) mod 2^32).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B&C).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 32 (2^32-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 32 (RV.resize 32 (node (id (free l)))) x
     (conj W (Pack.resize_same d st 32 (node (id (free l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 32 (node (id (mask l))) ((-x) mod 2^32)).
 { assert (R:0<=(-x) mod 2^32<2^32) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 32 (Z.land ((((2^32-1-x) mod 2^32+1) mod 2^32) mod 2^32) (Z.ones 32))=value 32 ((-x) mod 2^32)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^32-1-x) (2^32)) by lia.
   replace (2^32-1-x+1) with (-x+1*2^32) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 32 ltac:(lia) (node (id (free l))) _ _ _ (conj W V) Y))).
Qed.
Lemma marked d st p i : observed d st -> (p<5)%nat -> (i<32)%nat ->
 pick st 1 (put i p)=1 ->
 let x:=word st (id (free p)) in
 Z.testbit x (Z.of_nat i)=true /\ Z.testbit (-x) (Z.of_nat i)=true.
Proof.
 intros H P I A x.
 change (bitSlice (word st (id (pin p))) (Z.of_nat i) (Z.of_nat i+1)=1) in A.
 apply Z.eqb_eq in A.
 rewrite Reclaim.extract,(same _ _ _ _ _ (NpcDeepPickOrder.sent _ _ H p P)),Z.land_spec in A by lia.
 apply andb_true_iff in A as [A _].
 pose proof (data _ _ _ H P) as B.
 pose proof (same _ _ _ _ _ (NpcDeepPickOrder.and_gate _ _ H _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (ports p P)))))
   (NpcDeepPickOrder.get _ _ H _ (proj1 (ports p P)))
   (NpcDeepPickOrder.get _ _ H _ (proj1 (proj2 (ports p P)))))) as E.
 unfold NpcDeepPickOrder.val in *. rewrite <- E,B,Z.land_spec,Z.mod_pow2_bits_low in A by lia.
 exact (proj1 (andb_true_iff _ _) A).
Qed.
Lemma unique d st p i j : observed d st -> (p<5)%nat -> (i<32)%nat -> (j<32)%nat ->
 pick st 1 (put i p)=1 -> pick st 1 (put j p)=1 -> i=j.
Proof.
 intros H P I J U V.
 destruct (marked _ _ _ _ H P I U) as [A B].
 destruct (marked _ _ _ _ H P J V) as [C D].
 destruct (Nat.lt_trichotomy i j) as [X|[X|X]];[|exact X|].
 - pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) C D). congruence.
 - pose proof (PtwOneHot.least _ (Z.of_nat j) (Z.of_nat i) ltac:(lia) A B). congruence.
Qed.
End NpcDeepEpochPut.
