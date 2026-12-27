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

Module NpcDeepLdIqClash.
Lemma owner init env s t q k n:DutTrace.legal init env s t -> 0<=q<64 ->
 span s q t k -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 exists m,WbRobEnqueue.targets (fst(s k)) n m /\
 (LdOwnerOrigin.kind_at (fst(s k)) m=5 \/ LdOwnerOrigin.kind_at (fst(s k)) m=18).
Proof.
 intros L Q W X.
 destruct (LdOwnerOrigin.recent _ _ _ _ _ _ L Q (recent _ _ _ _ W)) as (i&I&N&_&Y).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(pose proof (proj1 W);lia))) as [d H].
 destruct (LdOwnerUnique.unique _ _ H _ I N) as [p S0].
 destruct (LdOwnerUnique.selected_id _ _ H _ _ I ltac:(rewrite S0;now left)) as [A [B J]].
 unfold LdOwnerMatrixRead.vector in Y. rewrite S0 in Y. cbn [map fold_right] in Y. rewrite Z.lor_0_r,J in Y.
 exists (LdOwnerShift.ordinal p). split;[split;[exact A|]|exact B].
 exact (eq_trans (f_equal fst (eq_sym Y)) X).
Qed.
Lemma conflict init env s t q k n j l:
 DutTrace.legal init env s t -> 0<=q<64 -> span s q t k ->
 LdOwnerRead.index (fst(s t)) q=Z.of_nat n -> unallocated s (S k) t n ->
 StqFastTypeQBHeldOneIssue.emission s t n j l -> False.
Proof.
 intros L Q W X U (J&B&E&Y&F&R).
 destruct (allocation _ _ _ _ _ _ _ L Q W X) as [N A].
 pose proof (proj1 W) as K.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ (prefix _ _ _ _ j L (proj2 J)) (proj1 J) B E)
   as (a&m&[r [Z V]]&(h&p&u&_&_&_&O&_)&M&T&_).
 pose proof (proj1 (proj1 Z)) as D.
 assert (Y0:WbRobEnqueue.targets (fst(s(S a))) n m) by exact (conj M (eq_trans (eq_sym T) Y)).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S a) L ltac:(lia))) as [d H].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H N Y0)) as A0.
 assert (Age:S a=k).
 { destruct (Nat.lt_trichotomy (S a) k) as [P|[P|P]];[|exact P|].
   - destruct (Nat.lt_ge_cases k j).
     + specialize (F a r Z). rewrite Y,Nat2Z.id in F. rewrite (F k ltac:(lia)) in A. discriminate.
     + rewrite (R k ltac:(lia)) in A. discriminate.
   - rewrite (U (S a) ltac:(lia)) in A0. discriminate. }
 subst k. destruct (owner _ _ _ _ _ _ _ L Q W X) as [b [G C]].
 rewrite (WbRobEnqueue.same _ _ _ _ _ H G Y0) in C.
 exact (NpcDeepLdIqInt.excludes _ _ _ _ H (proj1 M) O C).
Qed.
Theorem excluded init env s t q n j l:
 DutTrace.legal init env s (S t) -> (0<t)%nat -> 0<=q<64 -> active s t q ->
 present s q t=true -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 StqFastTypeQBHeldOneIssue.emission s t n j l -> False.
Proof.
 intros L T Q O B X Y.
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q O B X) as (k&W&_&U).
 exact (conflict _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Q W X ltac:(intros m Lm;apply U;lia) Y).
Qed.
End NpcDeepLdIqClash.
