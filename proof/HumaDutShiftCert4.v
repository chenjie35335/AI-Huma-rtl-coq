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
From Huma Require Import HumaDutGprLast HumaDutStatusBits HumaDutExAlu HumaDutExAluGpr HumaDutExAluDecode HumaDutExAluDecodeBus HumaDutExAluCore.
From Huma Require Import HumaDutExAluRows0 HumaDutExAluUnit0 HumaDutExAluPath0 HumaDutExAluDecoder0.
From Huma Require Import HumaDutExAluRows1 HumaDutExAluUnit1 HumaDutExAluPath1 HumaDutExAluDecoder1.
From Huma Require Import HumaDutExAluRows2 HumaDutExAluUnit2 HumaDutExAluPath2 HumaDutExAluDecoder2.
From Huma Require Import HumaDutExAluRows3 HumaDutExAluUnit3 HumaDutExAluPath3 HumaDutExAluDecoder3.
From Huma Require Import HumaDutExAluRows4 HumaDutExAluUnit4 HumaDutExAluPath4 HumaDutExAluDecoder4.
From Huma Require Import HumaDutExAluRows5 HumaDutExAluUnit5 HumaDutExAluPath5 HumaDutExAluDecoder5.
From Huma Require Import HumaDutExImmediate HumaDutGprLastAlu HumaDutExAluLogic HumaDutExAluTree
 HumaDutExAluControl0 HumaDutExAluControl1 HumaDutExAluControl2 HumaDutExAluControl3 HumaDutExAluControl4 HumaDutExAluControl5.
From Huma Require Import HumaDutExLogicImmediate HumaDutExAlu.
From Huma Require Import HumaDutShiftLane HumaDutShiftPack HumaDutShiftCheck.
Definition sh4:=ShiftLane.Layout (L 325329 190 4) (L 55702 161 325) (L 55765 190 884) (L 55766 193 207) (L 55767 195 256) (ShiftLane.lines 190 852 [55732;55733;55734;55735;55736;55737;55738;55739;55740;55741;55742;55743;55744;55745;55746;55747;55749;55750;55751;55752;55753;55754;55755;55756;55757;55758;55759;55760;55761;55762;55763;55764]) (ShiftLane.lines 196 695 [55768;55769;55770;55771;55772;55773;55774;55775;55776;55777;55778;55780;55781;55782;55783;55784;55785;55786;55787;55788;55789;55790;55791;55792;55793;55794;55795;55796;55797;55798;55799;55800]).
Lemma shift_checked4:ShiftLane.wired u4 adder4 sh4.
Proof.
  let m:=eval vm_compute in (ShiftCheck.mask u4 sh4) in apply (ShiftCheck.sound m).
  vm_compute. reflexivity.
Qed.
Lemma shift_out4: ExAluTree.packet_in (nth 1 (ExAluTree.others tree4) (ExAluTree.adder tree4))=ShiftPack.bank (ShiftLane.after sh4).
Proof. reflexivity. Qed.
