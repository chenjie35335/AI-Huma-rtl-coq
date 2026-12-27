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
From Huma Require Import HumaDutGprOpIssue HumaDutGprOpSource HumaDutGprOpIqTree HumaDutGprOpIqRoute HumaDutExAlu HumaDutStatusBits.
Module GprOpIqPacket.
Import MatchTree MatchExtract GprOpIqTree GprOpIqRoute GprOpSource.
(* The IQ stores the three busy flags in a separate array. *)
Definition payload z:=parts (cut z 126 42) (cut z 0 123) 42 123.
Definition same u v:=
 cut u 0 5=cut v 0 5 /\ cut u 107 13=cut v 107 13 /\
 cut u 126 1=cut v 126 1 /\ cut u 158 7=cut v 158 7.
Definition routed_packet st i u :=
 exists j, owns st i j /\ same u (payload (word st (port j))).
Lemma low z o n : 0<=o -> 0<n -> o+n<=123 -> cut (payload z) o n=cut z o n.
Proof.
 intros O N K. unfold payload,cut at 1. rewrite StqWrite.cut_split by lia.
 rewrite (proj2 (Z.ltb_lt o 123) ltac:(lia)).
 exact (nested z 0 123 o n ltac:(lia) O N K).
Qed.
Lemma high z o n : 123<=o -> 0<n -> o+n<=165 -> cut (payload z) o n=cut z (o+3) n.
Proof.
 intros O N K. unfold payload,cut at 1. rewrite StqWrite.cut_split by lia.
 rewrite (proj2 (Z.ltb_ge _ _) O).
 replace (o+3) with (126+(o-123)) by lia.
 exact (nested z 126 42 (o-123) n ltac:(lia) ltac:(lia) N ltac:(lia)).
Qed.
Lemma mid u z o n : cut u 107 13=cut (payload z) 107 13 -> 107<=o -> 0<n -> o+n<=120 ->
 cut u o n=cut z o n.
Proof.
 intros E O N W. rewrite low in E by lia.
 pose proof (f_equal (fun y=>cut y (o-107) n) E) as F.
 change (cut (bitSlice u 107 (107+13)) (o-107) n=cut (bitSlice z 107 (107+13)) (o-107) n) in F.
 rewrite !nested in F by lia. now replace (107+(o-107)) with o in F by lia.
Qed.
Lemma transfer d st i u c a :
 observed d st -> (i<8)%nat -> 0<=a<2^7 -> controls st i c a ->
 routed_packet st i u -> GprOpIssue.forwarded u st i.
Proof.
 intros H I B (A & X & Y & W & M & P & E & R) (j & J & U & V & N & T).
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I J) in U,V,N,T.
 pose proof (well_bus _ I) as S.
 destruct (wires _ I) as (D & X0 & X3 & X7 & XW & XM & XP & XE & XR).
 rewrite low in U by lia. rewrite high in N,T by lia.
 unfold GprOpIssue.forwarded. change StatusBits.field with cut.
 repeat apply conj.
 - rewrite U. exact (full _ _ _ 0 5 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X0 ltac:(rewrite A;lia)).
 - rewrite (mid _ _ 114 3 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 114 3 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X3 ltac:(rewrite X;destruct c;cbn [ExAlu.code];lia)).
 - rewrite (mid _ _ 107 7 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 107 7 _ H S ltac:(lia) ltac:(lia) ltac:(lia) X7 ltac:(rewrite Y;destruct c;cbn [ExAlu.funct7];lia)).
 - rewrite (mid _ _ 117 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 117 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XW ltac:(rewrite W;lia)).
 - rewrite (mid _ _ 118 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 118 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XM ltac:(rewrite M;lia)).
 - rewrite (mid _ _ 119 1 V ltac:(lia) ltac:(lia) ltac:(lia)).
   exact (full _ _ _ 119 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XP ltac:(rewrite P;lia)).
 - rewrite N. exact (full _ _ _ 129 1 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XE ltac:(rewrite E;lia)).
 - rewrite T. exact (full _ _ _ 161 7 _ H S ltac:(lia) ltac:(lia) ltac:(lia) XR ltac:(rewrite R;exact B)).
Qed.
End GprOpIqPacket.
