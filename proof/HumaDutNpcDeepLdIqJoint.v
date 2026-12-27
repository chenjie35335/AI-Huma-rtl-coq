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

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdIqSc
 HumaDutWbRobLoadFire HumaDutNpcDeepPartSource HumaDutNpcDeepLdFlow HumaDutWbRobEnqueue HumaDutNpcDeepLdWrite HumaDutNpcDeepLdBound.
From Huma Require Import HumaDutNpcDeepLdIqBlock HumaDutNpcDeepLdIqRelease HumaDutStqFastTypeQBHeldBefore
 HumaDutRobDoneRecovery HumaDutRobDoneIndex HumaDutStqFastTypeQBHeldAll HumaDutStqFastTypeQBHeldIntact HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldDest HumaDutMatchDecodeBus.
Module NpcDeepLdIqJoint.
Import CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu MatchDecodeBus StqFastTypeQBHeldBefore StqFastTypeQBHeldLong StqFastTypeQBHeldIntact.
Definition local (env:nat->State) (s:nat->IFF) j :=
 (forall k n u,(0<k<j)%nat -> (n<128)%nat -> (u<6)%nat ->
    flag (fst(s k)) (emit u)=true -> tag (fst(s k)) u=Z.of_nat n ->
    powered (env k)=true -> safe s k n u) /\
 (forall q n u k,(0<q<=j)%nat -> (n<128)%nat -> (u<6)%nat ->
    WbRob.enabled (fst(s q)) (win u)=true -> WbRob.rob_idx (fst(s q)) (win u)=Z.of_nat n ->
    start s q n u k -> StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s q)) (win u) ->
    RobRecover.live (fst(s k)) n -> Z.testbit (RobIndex.phy_pending (fst(s k)) n) 0=true ->
    delayed s q n u k).

Lemma overlap init env s j n u :
 DutTrace.legal init env s j -> history env s j -> (0<j)%nat ->
 NpcDeepLdIqRelease.overlap s j n u ->
 exists k,NpcDeepLdIqRelease.returned s j n u k /\ CsrPathRowIssue.fresh s k u /\ unallocated s k j n.
Proof.
 intros L G J (_&U&E&Y).
 assert (N:(n<128)%nat).
 { pose proof (bitSlice_bounds 101 108 (word (fst(s j)) (ReadZero.id (WbRob.packet (win u))))) as B.
   change (0<=WbRob.rob_idx (fst(s j)) (win u)<128) in B. lia. }
 destruct (StqFastTypeQBHeldAll.origin _ _ _ _ _ _ L J U E Y) as [v [A W]].
 pose proof A as [T [F [Z H]]].
 pose proof (power init env s v (prefix _ _ _ _ v L ltac:(lia)) (H v ltac:(lia))) as P0.
 destruct (intact _ _ _ _ L G v n u ltac:(lia) N U F Z P0 ltac:(intros;lia)) as [Fr [Liv Pend]].
 pose proof (proj2 (proj2 G) j n u v ltac:(lia) N U E Y A W Liv Pend) as Del.
 exists v. exact (conj (conj A W) (conj Fr (extend _ _ _ _ _ _ _ L N T Liv Del))).
Qed.
Theorem maintained init env s j :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> local env s j ->
 history env s j /\ NpcDeepLdIqRelease.valid s j.
Proof.
 intros L B [G D].
 assert (A:forall r,(r<=j)%nat -> history env s r).
 { intro r. induction r as [r IH] using lt_wf_ind. intros R. split.
   - intros q n t m Q X F N S0. refine (NpcDeepLdIqBlock.excluded init env s q n t m
       (prefix _ _ _ _ (S q) L ltac:(lia)) X F N ltac:(intros a i T;apply B;lia) _ S0).
     apply (NpcDeepLdIqActiveAge.reduce init env s q (prefix _ _ _ _ q L ltac:(lia))
         ltac:(intros a i T;apply B;lia)).
     apply NpcDeepLdIqRelease.reduce.
     intros p P v u O. exact (overlap _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (IH p ltac:(lia) ltac:(lia)) (proj1 P) O).
   - split;[intros k n u K;apply G;lia|intros q n u k Q;apply D;lia]. }
 split;[exact (A j ltac:(lia))|]. intros p P v u O.
 exact (overlap _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (A p ltac:(lia)) (proj1 P) O).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L B G. exact (NpcDeepLdIqRelease.fresh _ _ _ _ _ L B (proj2 (maintained _ _ _ _ L B G))). Qed.
End NpcDeepLdIqJoint.
