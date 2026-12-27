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
From Huma Require Import HumaDutSpecZero HumaDutRobMask HumaDutRobFlags HumaDutReclaim.
From Huma Require Import HumaDutPipelineRob.
Module SpecRetire.
Import GprPositiveFlow MatchPipe MatchDecodeBus MatchExtract GprOrigin GprOriginCert.
Module En:=GprPermitFlow.
Definition obey z:=SpecZero.safe (get z Address) (get z Suppress) (get z Permit).
Lemma zero:obey 0.
Proof. intro X. discriminate X. Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
  obey (word (fst (s j)) (in_key i)).
Proof.
  intros L I. set (st:=fst (s j)).
  change (SpecZero.safe (wb Rd st i) (wb Fp st i) (En.wb st i)).
  unfold st. clear st. revert L. induction j as [|j IH];intro L;
    rewrite
      (dispatch _ _ _ _ _ Rd L I),(dispatch _ _ _ _ _ Fp L I),(En.dispatch _ _ _ _ _ L I).
  - rewrite (GprPermit.reset0 _ _ _ _ L). exact zero.
  - destruct (powered _);[|exact zero]. destruct (take_rename _);[exact (SpecZero.decoded _ _ _ _ _ L I)|].
    rewrite (latchR _ _ _ _ _ Rd L I),(latchR _ _ _ _ _ Fp L I),(En.latchR _ _ _ _ _ L I).
    exact (IH (DutEdge.previous _ _ _ _ L)).
Qed.
Lemma row start env s j n : DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  assert (Z:obey 0) by exact zero.
  exact (PipelineRob.row start env s j n obey Z (sent start env s)).
Qed.
Lemma live start env s j i:
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in Reclaim.enabled st i=true -> Dest.dest st i<>0.
Proof.
 intros L I st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold Reclaim.enabled. rewrite (RobFlags.evaluate d st H _ _ I (RobFlags.checked _ I)),
   (RobMask.mask_bit d st H _ I). unfold RobFlags.allowed.
 rewrite !andb_true_iff,negb_true_iff. intros [[[[R P] E] N] F].
 apply Z.eqb_eq in P. unfold RobFlags.on in F. apply negb_true_iff in F. apply Z.eqb_neq in F.
 pose proof (row _ _ _ _ (RobPhysical.index st i) L) as A.
 change (obey (source s (S j) i)) in A. unfold obey in A.
 rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I),
   <- (GprOrigin.read _ _ _ _ _ Address L I) in A.
 apply A;[exact P|].
 change (bitSlice (word st (Dest.row i)) 86 87=0).
 pose proof (bitSlice_bounds 86 87 (word st (Dest.row i))) as B.
 change (0<=bitSlice (word st (Dest.row i)) 86 87<2) in B.
 change (bitSlice (word st (Dest.row i)) 86 87<>1) in F. lia.
Qed.
End SpecRetire.
