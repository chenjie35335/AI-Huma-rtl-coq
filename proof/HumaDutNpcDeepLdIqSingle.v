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
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutGprIqMask HumaDutPtwNextOneHot
 HumaDutMatchFtqLogic HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqExclusive.
Module NpcDeepLdIqSingle.
Import MatchFtqBus NpcDeepLdIqLayout NpcDeepLdIqExclusive.
Definition neg l:=nth l [(L 22880 521 626);(L 22886 535 464);(L 22893 568 508);(L 22899 585 136);(L 22906 640 208);(L 22912 649 819)] (L 0 0 0).
Definition source:=free.
Definition inc:=mask.
Definition out:=chosen.
Definition circuit a b c o :=
 located (ReadZero.page a) (idx a) (id a) 64 /\
 row_at cells (ReadZero.page b) (idx b) = Some (assignment (id b) 64 (VExprUniOp VUniNeg (RV.resize 64 (node (id a))))) /\
 row_at cells (ReadZero.page c) (idx c) = Some (assignment (id c) 64 (VExprBinOp VBinAdd (node (id b)) (RV.lit 64 1))) /\
 row_at cells (ReadZero.page o) (idx o) = Some (assignment (id o) 64 (VExprBinOp VBinBAnd (node (id a)) (node (id c)))).
Lemma cert l : (l<6)%nat -> circuit (source l) (neg l) (inc l) (out l).
Proof. intro I. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<6)%nat ->
 let x:=word st (id (source l)) in
 word st (id (out l))=Z.land x ((-x) mod 2^64).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B&C).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (node (id (source l)))) x
     (conj W (Pack.resize_same d st 64 (node (id (source l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (inc l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) (node (id (source l))) _ _ _ (conj W V) Y))).
Qed.
Lemma least d st p i : observed d st -> (p<6)%nat -> (i<64)%nat -> pick st 1 (put i p)=1 ->
  forall j,(j<i)%nat -> pick st 1 (put j p)<>1.
Proof.
 intros H P I A j J B.
 pose proof (MatchFtqBus.same _ _ _ _ _ (NpcDeepLdIqOrder.sent _ _ H p P)) as U.
 change (bitSlice (word st (id (pin p))) (Z.of_nat i) (Z.of_nat i+1)=1) in A.
 change (bitSlice (word st (id (pin p))) (Z.of_nat j) (Z.of_nat j+1)=1) in B.
 apply Z.eqb_eq in A,B. rewrite Reclaim.extract,U,!Z.land_spec in A,B by lia.
 apply andb_true_iff in A as [X _]. apply andb_true_iff in X as [X Y].
 apply andb_true_iff in B as [F _]. apply andb_true_iff in F as [F _].
 pose proof (data d st p H P) as D.
 assert (C:word st (id (chosen p))=Z.land (word st (id (free p))) (word st (id (mask p)))).
 { destruct (ports p P) as (R&S&_&K&_).
   exact (MatchFtqBus.same _ _ _ _ _ (NpcDeepLdIqOrder.and_gate _ _ H _ _ _ _ _ K
     (NpcDeepLdIqOrder.get _ _ H _ R) (NpcDeepLdIqOrder.get _ _ H _ S))). }
 unfold out,source in D. rewrite C in D.
 apply (f_equal (fun x=>Z.testbit x (Z.of_nat i))) in D. cbn beta in D.
 unfold NpcDeepLdIqOrder.val in X,Y,F.
 rewrite !Z.land_spec,X,Y,Z.mod_pow2_bits_low in D by lia. cbn [andb] in D.
 pose proof (PtwOneHot.least _ (Z.of_nat j) (Z.of_nat i) ltac:(lia) X (eq_sym D)). congruence.
Qed.
End NpcDeepLdIqSingle.
