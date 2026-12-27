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
From Huma Require Import HumaDutArbGate HumaDutExMulMask.
From Huma Require Import HumaDutGprIqMask HumaDutGprOpIqPacket HumaDutGprOpIqRoute.
Module NpcDeepIqLayout.
Import MatchTree MatchExtract GprIqMask.
Definition bases:=[243863;244226;244589;244688;244721;244754;244787;244820;244853;244886;243896;243929;243962;243995;244028;244061;244094;244127;244160;244193;244259;244292;244325;244358;244391;244424;244457;244490;244523;244556;244622;244655].
Definition base i:=nth i bases 0.
Definition regcell k:=if k <? 244851 then L k 854 (Z.to_nat (k-243366)) else L k 855 (Z.to_nat (k-244851)).
Definition full l w:=Tap (id l) w None (ReadZero.page l) (idx l).
Definition stored i:=
 let f:=fun n w=>Field w (full (regcell (base i+n)) w) in
 (Cat (Cat (Cat (f 5 7) (Cat (Cat (f 20 7) (f 24 7)) (Cat (f 26 7) (f 6 6)))) (Cat (Cat (Cat (f 7 3) (f 11 1)) (Cat (f 3 1) (f 17 1))) (Cat (Cat (f 21 1) (f 25 1)) (Cat (f 4 1) (f 18 1))))) (Cat (Cat (Cat (Cat (f 22 1) (f 19 1)) (Cat (f 23 1) (f 12 1))) (Cat (Cat (f 8 3) (f 9 7)) (Cat (f 10 32) (f 0 5)))) (Cat (Cat (Cat (f 1 32) (f 2 12)) (Cat (f 16 7) (f 28 6))) (Cat (Cat (f 27 1) (f 13 6)) (Cat (f 15 1) (f 14 5)))))).
Definition held st i:=contents st (stored i).
Definition ps:list nat:=[854;855]%nat.
Lemma cert : let f:=pages ps in forallb (fun i=>ok f (stored i)) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fields i : (i<32)%nat -> well (stored i) /\ width_of_tree (stored i)=165.
Proof.
 intro I. split;[apply (checked ps)|reflexivity].
 exact (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 32 0 i) ltac:(lia))).
Qed.
Definition port j := nth j [224661;224696;224730;224765;224799] 0.
Definition incoming j:=
 let p:=L (port j) 650 (977+j) in
 Cat (Field 42 (t p 168 126)) (Field 123 (t p 168 0)).
Lemma data j : (j<5)%nat -> well (incoming j) /\ width_of_tree (incoming j)=165.
Proof. intro J. do 5 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition signals:=[(L 32781 523 491);(L 32788 538 282);(L 32794 570 628);(L 32801 618 7);(L 32807 641 664)].
Definition put i j:=t (nth j signals (L 0 0 0)) 32 (Z.of_nat i).
Definition controls:=[(L 32486 133 42);(L 32530 163 211)].
Definition take l i:=t (nth l controls (L 0 0 0)) 32 (Z.of_nat i).
Definition args:=[32599;32688].
Definition arg l:=nth l args 0.
End NpcDeepIqLayout.
