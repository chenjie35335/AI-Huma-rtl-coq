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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqForward HumaDutNpcDeepLdIqFit HumaDutExLoadMux
 HumaDutFtqPcIndex HumaDutMatchFtqLogic HumaDutPc.
Import LdOwnerRank.

From Huma Require Import HumaDutGprIqCompare HumaDutGprIqRequest HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutWbRobGroup HumaDutWbRobIssue HumaDutNpcNextExpect HumaDutNpcNextCond HumaDutArbKill
 HumaDutGprIqGrant HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutWbRobLatest HumaDutWbRobNonzero
 HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu HumaDutWbRob
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdIssue HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqFree
 HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer HumaDutFrontRetired HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutNpcDeepLdIqInt HumaDutStqFastTypeQBHeldOneIssue HumaDutWbRobEdge HumaDutWbRobOwner HumaDutWbRobOwned HumaDutStqFastTypeQBUnited HumaDutRobDoneHistory.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqClash.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdPacket HumaDutNpcDeepLdBound HumaDutExLoadAgHistory HumaDutExLoadAgSelect
 HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint
 HumaDutPipelineCoverage HumaDutWbRobResident HumaDutLdOwnerRead HumaDutLdOwnerHistory.

From Huma Require Import HumaDutPipeline HumaDutWbRobTagTrace HumaDutStateNextRetiredTag HumaDutWbRobCommit.
Module NpcDeepLdIqAgAge.
Theorem origin init env s j q n :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (0<j)%nat -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s j)) q=true ->
 LdOwnerRead.index (fst(s j)) q=Z.of_nat n ->
 exists k a, ExLoadAgHistory.paired s j q k a /\ present s q a=true /\
 LdOwnerRead.index (fst(s a)) q=Z.of_nat n /\ recorded_tag (fst(s a)) n=recorded_tag (fst(s j)) n.
Proof.
 intros L B J Q Sent E.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (Iso:NpcDeepLdIqUnique.isolated s (S j)).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 assert (Guard:NpcDeepLdIqGuard.local env s (S j)).
 { apply (NpcDeepLdIqCard.reduce _ _ _ _ L). apply (NpcDeepLdIqFit.reduce _ _ _ _ L).
   apply (NpcDeepLdIqFree.reduce _ _ _ _ L). exact (NpcDeepLdIqPicker.reduce _ _ _ _ L Iso). }

 assert (D:NpcDeepLdDefer.local s (S j)).
 { apply (NpcDeepLdArrival.reduce _ _ _ _ L).
   apply (NpcDeepLdIntact.reduce _ _ _ _ L).
   apply (NpcDeepLdIqUnique.reduce _ _ _ _ L).
   apply (NpcDeepLdIqLifetime.reduce _ _ _ _ L).
   exact (NpcDeepLdIqGuard.reduce _ _ _ _ L Guard). }
 assert (Steps:NpcDeepLdAg.steps s j q).
 { intros t T. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exact (NpcDeepLdPacket.advanced _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q
     (proj1 (D t ltac:(lia) q Q)) (NpcDeepLdBound.response _ _ H _ Q)
     (proj1 (proj1 Guard t ltac:(lia)) q Q)). }
 destruct (generation _ _ _ _ q j n L ltac:(lia) Q Active (proj1 (andb_prop _ _ Sent)) E) as (k&W&Live&U).
 destruct (NpcDeepLdAg.origin _ _ _ _ _ _ K Q W Steps Sent) as [a Y].
 exists k,a. split;[exact Y|]. destruct Y as [_ [A [J0 [Ac _]]]].
 split;[exact (proj1 (D a ltac:(lia) q Q) Ac)|].
 split;[exact (eq_trans (f_equal (@fst Z Z) (older _ _ _ _ _ _ a K Q W ltac:(lia))) E)|].
 pose proof (proj1 (allocation _ _ _ _ _ _ _ K Q W E)) as N.
 symmetry. refine (Pipeline.stable eq (@eq_refl Z) (@eq_trans Z) (DutTrace.legal init env s)
    (fun t=>recorded_tag (fst(s t)) n) (fun t=>(a<=t<j)%nat) (DutEdge.previous init env s)
    _ a j K ltac:(lia) (fun t T=>T)).
 intros t Lt T. rewrite (WbRobTag.capture _ _ _ _ _ Lt N (U t ltac:(lia))).
 assert (P:present s q (S t)=true) by (apply (proj2 (proj2 (proj2 W)));lia).
 pose proof (proj2 (powered _ _ _ _ _ Lt Q P)) as X.
 pose proof (DutEdge.previous _ _ _ _ Lt) as LL.
 rewrite (WbRobCommit.running _ _ _ _ LL (StateNextRetiredTag.run _ _ _ _ LL X)).
 reflexivity.
Qed.
End NpcDeepLdIqAgAge.
