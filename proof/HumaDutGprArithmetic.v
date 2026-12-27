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
From Huma Require Import HumaDutGprPositive HumaDutEdgeRetire HumaDutStqFastTypeRetire HumaDutLdEnable.
Module GprArithmetic.
Import GprOrigin GprOriginMatch GprPositiveLookup GprPositiveAddress.
Theorem all start env s j n :
  DutTrace.legal start env s (S j) ->
  let prev:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
  let x:=insn (source s j i) in
  (62<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> CsrIrq.taken prev=false ->
   PhysicalChecker.matching prev st i /\ (CsrIrq.synchronous prev=false /\ ResultRd.trapped st=false /\ LoadDecode.accepted st=true) /\ encoding x /\
   ((69<=n)%nat -> bitSlice x 7 12<>0 -> UValue.write st x (Capture.prior prev i pc pc_in) =
      Some (ExLoadReplay.read s j i))) ->
  PhysicalEvent.passes st n.
Proof.
 intros L prev st i x N K.
 assert (Clear:Priority.event (env j) (env (S j)) prev i -> CsrIrq.taken prev=false ->
    CsrIrq.synchronous prev=false -> RobFlags.exceptions prev i=false).
 { intros E R T. apply (StqFastTypeRetire.clean _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E).
   unfold LdEnable.trap. fold prev. now rewrite R,T. }
 destruct (le_dec n 66) as [B|B].
 - refine (GprSplit.on_trace _ _ _ _ n L N _). intros E R.
   rewrite (proj2 (Nat.leb_le _ _) B).
   intros _ _ A. exact (proj1 (K E R) (or_intror A)).
 - destruct (le_dec n 68) as [D|D].
   + refine (GprPositive.on_trace _ _ _ _ n L ltac:(lia) _). intros E R.
     destruct (K E R) as (M & (S0 & T & A) & X & _).
     exact (conj (Clear E R S0) (conj T (conj A (conj M X)))).
   + refine (GprSplit.on_trace _ _ _ _ n L N _). intros E R.
     rewrite (proj2 (Nat.leb_gt n 66) ltac:(lia)),(proj2 (Nat.leb_gt n 68) ltac:(lia)).
     destruct (K E R) as (M & P & X & W).
     pose proof (proj2 (GprPositive.reduce _ _ _ _ L E M (conj (Clear E R (proj1 P)) (conj R (proj2 P))) X) (W ltac:(lia))) as G.
     exact (proj2 (proj2 (proj1 (GprCommit.equivalent _ _ _ _ L
       (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) G))).
Qed.
End GprArithmetic.
