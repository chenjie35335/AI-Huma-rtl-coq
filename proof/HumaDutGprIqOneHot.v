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
From Huma Require Import HumaDutGprIqLayout HumaDutGprIqMask HumaDutPtwNextOneHot
 HumaDutMatchFtqLogic HumaDutReclaim.
Module GprIqOneHot.
Import GprIqLayout GprIqMask MatchFtqBus.
Definition circuit a b c o :=
 located (ReadZero.page a) (idx a) (id a) 64 /\
 row_at cells (ReadZero.page b) (idx b) = Some (assignment (id b) 64 (VExprUniOp VUniNeg (RV.resize 64 (node (id a))))) /\
 row_at cells (ReadZero.page c) (idx c) = Some (assignment (id c) 64 (VExprBinOp VBinAdd (node (id b)) (RV.lit 64 1))) /\
 row_at cells (ReadZero.page o) (idx o) = Some (assignment (id o) 64 (VExprBinOp VBinBAnd (node (id a)) (node (id c)))).
Definition source l:=nth l [L 15893 123 697;L 15909 160 74;L 15988 193 23;L 16067 222 207;L 16080 268 5;L 16162 279 479] (L 0 0 0).
Definition neg l:=nth l [L 15894 129 145;L 15910 161 120;L 15989 195 18;L 16068 247 96;L 16082 268 365;L 16163 285 81] (L 0 0 0).
Definition inc l:=nth l [L 15895 130 573;L 15911 162 71;L 15990 196 387;L 16069 250 71;L 16083 269 428;L 16164 286 390] (L 0 0 0).
Definition out l:=nth l controls (L 0 0 0).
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
Lemma selected d st l i : observed d st -> (l<6)%nat -> (i<64)%nat -> pick st 1 (take l i)=1 ->
 owner st (take l) 64 i.
Proof.
 intros H L I A. split;[exact I|]. intros j J.
 set (x:=word st (id (source l))). set (y:=word st (id (out l))).
 change (bitSlice y (Z.of_nat i) (Z.of_nat i+1)=1) in A.
 change (bitSlice y (Z.of_nat j) (Z.of_nat j+1)=Z.b2z (Nat.eqb i j)).
 destruct (Nat.eqb_spec i j) as [<-|D];[exact A|].
 pose proof (data _ _ _ H L) as E. fold x y in E.
 apply Z.eqb_eq in A. rewrite Reclaim.extract,E,Z.land_spec,Z.mod_pow2_bits_low in A by lia.
 apply andb_true_iff in A as [B C].
 assert (K:Z.testbit y (Z.of_nat j)=false).
 { rewrite E,Z.land_spec,Z.mod_pow2_bits_low by lia.
   destruct (Nat.lt_ge_cases j i).
   - rewrite (PtwOneHot.least _ (Z.of_nat j) (Z.of_nat i) ltac:(lia) B C). reflexivity.
   - destruct (Z.testbit x (Z.of_nat j)) eqn:R;[|reflexivity].
     destruct (Z.testbit (-x) (Z.of_nat j)) eqn:T;[|reflexivity].
     pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) R T). congruence. }
 rewrite <- Reclaim.extract in K by lia. apply Z.eqb_neq in K.
 pose proof (bitSlice_bounds (Z.of_nat j) (Z.of_nat j+1) y) as U.
 replace (Z.max 0 (Z.of_nat j+1-Z.of_nat j)) with 1 in U by lia. cbn [Z.b2z] in *. lia.
Qed.
End GprIqOneHot.
