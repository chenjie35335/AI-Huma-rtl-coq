From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteFault.

From Huma Require Import HumaDutPipelineWriteCurrent HumaDutPipelineWriteResource
 HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode HumaDutStqFastTypeQPlain
 HumaDutWbRobRetained HumaDutStateNextProducer.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineEpochTight HumaDutPipelineWriteWindow HumaDutPipelineWriteDc
 HumaDutPipelineWriteContest HumaDutPipelineWriteCool HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutPipelineEpochResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochFirst HumaDutPipelineEpochReply HumaDutPipelineWriteRs
 HumaDutPipelineWriteCache HumaDutReadZero HumaDutBus HumaDutPipelineWriteHistory.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty HumaDutPipelineWriteStampSource
 HumaDutPipelineWriteStampTrail HumaDutPipelineWriteFourth HumaDutPipelineRetryCause HumaDutPipelineWriteAgain
 HumaDutPipelineWriteValid HumaDutReadRoute HumaDutPipelineWriteBits HumaDutStqFastTypeQBHeldFeedback.
Import Bus ReadZero PipelineWriteStampSource PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteFeedback HumaDutPipelineWriteHandoff HumaDutPipelineWriteSilent HumaDutPipelineWriteRsMux
 HumaDutPipelineEpochPrior HumaDutPipelineWritePort HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqS2Grant HumaDutPipelineWriteReq.
From Huma Require Import HumaDutEdge HumaDutPipelineEpochVector HumaDutPipelineEpochLogic HumaDutNpcDeepLdIqLsuStage
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqRpIssued.
From Huma Require Import HumaDutPipelineEpochConcurrent.
Import PipelineEpochConcurrent PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineWriteKilled HumaDutPipelineWriteService
 HumaDutPipelineWriteCross HumaDutPipelineEpochForty HumaDutPipelineEpochCost HumaDutPipelineEpochBank.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochStart HumaDutPipelineEpochBudget
 HumaDutPipelineEpochRate HumaDutPipelineWriteCount HumaDutPipelineEpochDelay.
Import PipelineEpochStart PipelineEpochBudget.

From Huma Require Import HumaDutPipelineEpochGate HumaDutPipelineEpochWinner HumaDutPipelineEpochRequest
 HumaDutPipelineEpochBoot HumaDutPipelineStoreRound HumaDutPipelineEpochRapid HumaDutPipelineEpochPrefix
 HumaDutNpcDeepLdIqS2Address HumaDutNpcDeepLdIqS2Priority HumaDutPipelineWriteDcl HumaDutPipelineWriteClass.

From Huma Require Import HumaDutPipelineEpochInterpose.

Module PipelineEpochOrder.
Definition charged env s q k i r:=
 (8<=k<r /\ 16<=r)%nat /\ ~(16|count s q k r) /\
 exists t,(k<=t<r)%nat /\ quiet s q k t /\
 ((past env s q i k t /\ (48<=k)%nat) \/ (stalled env s q k t /\ (t+3<=r)%nat)).
Lemma earlier init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 (14<=i<18 /\ 14<=l<18 /\ k<r /\ r<=S j)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineEpochRequest.routed env s q j i k ->
 PipelineWriteContest.claimed env s l q r -> (i=17%nat -> PipelineEpochRequest.fresh s q j k) ->
 tracked s q j i k -> age s q k<>age s q r -> charged env s q k i r.
Proof.
 intros L N Q T X Src C2 Fresh Tr D.
 pose proof (PipelineEpochBoot.first _ _ _ _ q k i L N Q ltac:(lia) (proj1 (proj2 Src))) as K.
 assert (A:~(16|count s q k r)) by (intro Y;exact (D (PipelineEpochRequest.modular _ _ _ _ q k r L Q ltac:(lia) Y))).
 destruct (PipelineEpochInterpose.first _ _ _ _ q k r i l L N Q ltac:(lia) X Src C2 Fresh Tr)
  as (t&J&W&[P|P]).
 - pose proof P as (p&u&V&_&(_&_&C&_)&_&m&M&_&B).
   pose proof (PipelineEpochBoot.first _ _ _ _ q u p L N Q ltac:(lia) C) as U.
   split;[lia|]. split;[exact A|]. exists t. split;[exact J|]. split;[exact W|]. left. split;[exact P|lia].
 - pose proof P as (u&_&_&_&F&_&G).
   pose proof (PipelineEpochRapid.next _ _ _ _ _ L N Q t (Nat.pred r)
     ltac:(lia) ltac:(intros b B;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ b L
      (proj1 T) X (proj1 Src) ltac:(lia))) F
       (PipelineEpochThird.sent _ _ _ _ q r l L Q ltac:(lia) C2)) as U.
   split;[lia|]. split;[exact A|]. exists t. split;[exact J|]. split;[exact W|]. right. split;[exact P|lia].
Qed.
Lemma finish init env s j q k i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 (14<=i<18)%nat -> PipelineWriteDcl.returned (fst(s(S j))) q i ->
 source env s q j i k -> quiet s q k (S j) \/ lap40 s q k (S j).
Proof.
 intros L N Q I X Src. pose proof Src as ([K _]&C&_&_&E).
 destruct (lap _ _ _ _ q k (S j) L Q ltac:(lia) E) as (m&M).
 pose proof (range s q k (S j) ltac:(lia)) as Y.
 destruct (Z.eq_dec m 0) as [->|D];[left;apply none;lia|].
 right. exists m. split;[lia|]. split;[lia|].
 assert (Bound:(1<k<S j /\ S j<=S j)%nat). { split;[split;[exact (proj1 K)|]|lia]. destruct (Nat.eq_dec k (S j)) as [Z|A];[rewrite Z in M;unfold count in M;lia|lia]. }
 pose proof (PipelineEpochPrefix.prior_distance _ _ _ _ q (S j) k (8*m)
   L N Q Bound
   (fun u => PipelineEpochInterval.powered _ _ _ _ _ _ _ u L I X (proj1 Src))
   (PipelineEpochThird.sent _ _ _ _ q k i L Q ltac:(lia) C) ltac:(lia)). lia.
Qed.
End PipelineEpochOrder.
