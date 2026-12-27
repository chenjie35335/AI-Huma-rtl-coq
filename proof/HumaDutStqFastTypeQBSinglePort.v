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

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeQBWidthSelect.
From Huma Require Import HumaDutStqFastTypeQBWidthExclusive HumaDutStqFastTypeAmoWrite.
Module StqFastTypeQBSinglePort.
Import StqFastTypeQBWidthSelect GprIqMask MatchFtqBus StqFastTypeQBWidthExclusive.
Definition neg l:=nth l [(ReadZero.L 27503 520 20);(ReadZero.L 27509 532 928);(ReadZero.L 27516 565 49);(ReadZero.L 27522 579 911)] (L 0 0 0).
Definition circuit a b c :=
 located (ReadZero.page a) (idx a) (id a) 64 /\
 row_at cells (ReadZero.page b) (idx b) = Some (assignment (id b) 64 (VExprUniOp VUniNeg (RV.resize 64 (node (id a))))) /\
 row_at cells (ReadZero.page c) (idx c) = Some (assignment (id c) 64 (VExprBinOp VBinAdd (node (id b)) (RV.lit 64 1))).
Lemma cert l : (l<4)%nat -> circuit (free l) (neg l) (mask l) .
Proof. intro I. do 4 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<4)%nat ->
 let x:=word st (id (free l)) in
 word st (id (mask l))= ((-x) mod 2^64).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (node (id (free l)))) x
     (conj W (Pack.resize_same d st 64 (node (id (free l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (mask l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ Y).
Qed.
Lemma selected_bit d st l i : observed d st -> (l<4)%nat -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) l ->
 let x:=word st (id (free l)) in
 Z.testbit x (Z.of_nat i)=true /\ Z.testbit (-x) (Z.of_nat i)=true.
Proof.
 intros H L0 I A x.
 pose proof (StqFastTypeQBWidthSelect.selected st (put i) _ l ltac:(apply Nat2Z.is_nonneg) (write_masks _ I) A) as M.
 change (Z.testbit (word st (id (pin l))) (Z.of_nat i)=true) in M.
 rewrite (same _ _ _ _ _ (sent _ _ H _ L0)),!Z.land_spec in M.
 unfold val in M. rewrite (data _ _ _ H L0),Z.mod_pow2_bits_low in M by lia.
 apply andb_true_iff in M as [M _]. exact (proj1 (andb_true_iff _ _) M).
Qed.
Lemma at_most d st l i j : observed d st -> (l<4)%nat -> (i<j<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) l ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports j) l -> False.
Proof.
 intros H L I A B. pose proof (selected_bit _ _ _ i H L ltac:(lia) A) as M.
 pose proof (selected_bit _ _ _ j H L ltac:(lia) B) as N.
 pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) (proj1 N) (proj2 N)) as E.
 cbv zeta in M. rewrite E in M. discriminate (proj1 M).
Qed.
Theorem unique d st l i j : observed d st -> (l<4)%nat -> (i<64)%nat -> (j<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports i) l ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoWrite.ports j) l -> i=j.
Proof.
 intros H L I J A B. destruct (Nat.lt_trichotomy i j) as [K|[K|K]];[|exact K|];
 exfalso;[exact (at_most _ _ _ i j H L ltac:(lia) A B)|exact (at_most _ _ _ j i H L ltac:(lia) B A)].
Qed.
End StqFastTypeQBSinglePort.
