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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutCsrPathRowHistory HumaDutCsrPathRowLaunch HumaDutCsrPathRowRead HumaDutCsrPathRowDispatch
 HumaDutCsrPathDispatch HumaDutCsrPathIq HumaDutCsrPathIqFf HumaDutRobDoneDispatch HumaDutGprOpIqTree HumaDutGprOpIqPacket.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqExclusive HumaDutMatchFtqEdge HumaDutPtwNextOneHot HumaDutGprIqOrder HumaDutGprIqOneHot HumaDutMatchFtqLogic HumaDutGprIqCapacity.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldDest
 HumaDutStateNextProducer HumaDutStateNextLocal HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldOnceSlot.
Module StqFastTypeQBHeldAccount.
Import StqFastTypeQBHeldOneIssue StqFastTypeQBHeldDest StateNextProducer StateNextLocal
 StqFastTypeQBHeldOnceEdge StqFastTypeQBHeldOnceSlot.
(* Input port numbering is the reverse of WbRob.mapping. A delayed
   response may originate on any earlier cycle of this ROB generation. *)
Definition delivery (s:nat->IFF) j a :=
 forall n w l r, port (fst(s j)) n w l r -> WbRob.regtag (fst(s j)) w=a ->
 exists k u, nth_error (rev WbRob.mapping) u=Some (w,(l,r)) /\
  emission s j n k u /\ dest (fst(s k)) u=a /\
  (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Definition waiting st a :=
 forall n z, int_result st n a z -> in_window st n /\ RobIndex.phy_pending st n<>0.
Definition memory st a := forall n z, mem_result st n a z -> has st a n.
Lemma bounded st n w l r : port st n w l r -> (n<128)%nat.
Proof.
 intros [M [S Y]].
 refine (StateNextProducer.bound st n (WbRob.regtag st w) (ArbInteger.result st r) (or_introl _)).
 exists w,l,r. exact (conj M (conj S (conj eq_refl (conj Y eq_refl)))).
Qed.
Theorem matched init env s j a :
 DutTrace.legal init env s j -> a<>0 -> delivery s j a ->
 waiting (fst(s j)) a -> memory (fst(s j)) a -> account (fst(s j)) a.
Proof.
 intros L NZ D W M n z [I|I];[|exact (M n z I)].
 pose proof (W n z I) as V.
 destruct I as (w&l&r&Z&S&A&Y&_).
 assert (P:port (fst(s j)) n w l r) by exact (conj Z (conj S Y)).
 pose proof (bounded _ _ _ _ _ P) as N.
 destruct (D _ _ _ _ P A) as (k&u&_&U&T&R).
 pose proof (eq_trans (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ L N U R) T) as E.
 exact (conj (conj (conj N V) (fun Q=>NZ (eq_trans (eq_sym E) Q))) E).
Qed.
Theorem distinct init env s j a n :
 DutTrace.legal init env s j -> delivery s j a ->
 (forall z,~mem_result (fst(s j)) n a z) -> local (fst(s j)) a n.
Proof.
 intros L D M. split;[exact M|].
 intros w l r w' l' r' P P' A A'.
 destruct (D _ _ _ _ P A) as (k&u&B&X&_).
 destruct (D _ _ _ _ P' A') as (q&v&C&Y&_).
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ L
    (bounded _ _ _ _ _ P) X Y) as [-> ->]. rewrite B in C. now inversion C.
Qed.
End StqFastTypeQBHeldAccount.
