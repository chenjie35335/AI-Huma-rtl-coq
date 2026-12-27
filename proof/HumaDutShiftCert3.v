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
Definition sh3:=ShiftLane.Layout (L 325648 189 169) (L 55214 161 311) (L 55277 190 845) (L 55278 193 199) (L 55279 195 238) (ShiftLane.lines 190 813 [55244;55245;55246;55247;55248;55249;55250;55251;55252;55253;55254;55255;55256;55257;55258;55259;55260;55261;55262;55263;55264;55265;55266;55267;55269;55270;55271;55272;55273;55274;55275;55276]) (ShiftLane.lines 196 656 [55280;55281;55282;55283;55284;55285;55286;55287;55288;55289;55290;55291;55292;55293;55294;55295;55296;55297;55298;55300;55301;55302;55303;55304;55305;55306;55307;55308;55309;55310;55311;55312]).
Lemma shift_checked3:ShiftLane.wired u3 adder3 sh3.
Proof.
  let m:=eval vm_compute in (ShiftCheck.mask u3 sh3) in apply (ShiftCheck.sound m).
  vm_compute. reflexivity.
Qed.
Lemma shift_out3: ExAluTree.packet_in (nth 1 (ExAluTree.others tree3) (ExAluTree.adder tree3))=ShiftPack.bank (ShiftLane.after sh3).
Proof. reflexivity. Qed.
