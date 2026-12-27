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

From Huma Require Import HumaDutPipelineEpochDistinct.
Import PipelineEpochRate.

From Huma Require Import HumaDutPipelineEpochDebit HumaDutPipelineEpochRapid.
Import PipelineEpochDebit.

From Huma Require Import HumaDutPipelineEpochBootQueue HumaDutNpcDeepLdIqSources
 HumaDutNpcDeepLdFlow HumaDutNpcDeepLdWindow HumaDutNpcDeepLdBound HumaDutCsrPathIqLoadPending.
Module PipelineEpochBoot.
Lemma sent_at init env s h q a :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (0<a<h)%nat -> MatchDecodeBus.powered (env a)=true -> sent s q a=true ->
 exists u,(5<=u /\ u+2<=a)%nat /\ NpcDeepLdWindow.span s q a u.
Proof.
 intros L N Q A P F.
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (PipelineEpochLaunch.source _ _ _ H Q F) as (z&I&M&G).
 pose proof (PipelineEpochResident.occupied _ _ _ _ z
   (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia))
   ltac:(intros c e U;apply N;lia) ltac:(lia) I M) as U.
 unfold NpcDeepLdIqLsuPairs.index in U. rewrite G in U.
 assert (Busy:NpcDeepLdWindow.present s q a=true).
 { unfold NpcDeepLdWindow.present,NpcDeepLdState.busy.
   rewrite negb_true_iff,Z.eqb_neq. unfold NpcDeepLdKeep.state in U. lia. }
 assert (W:forall j,(0<j<a)%nat -> NpcDeepLdWindow.retains (fst(s j)) (fst(s(S j))) q).
 { intros j E. pose proof (WbRobRetained.prefix _ _ _ _ (S j) K ltac:(lia)) as O.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ O)) as [e B].
   exact (NpcDeepLdFlow.keeps _ _ _ _ q O Q (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N j ltac:(lia) q Q))
     (NpcDeepLdBound.response _ _ B q Q)). }
 destruct (NpcDeepLdWindow.history _ _ _ _ q K ltac:(lia) Q W Busy) as [u T].
 pose proof T as (J&O&C&S0).
 pose proof (NpcDeepLdWindow.powered _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q O) as [B R].
 pose proof (WbRobRetained.prefix _ _ _ _ u L ltac:(lia)) as Y.
 destruct (Frame.at_edge _ _ _ _ Y) as [e D].
 destruct (NpcDeepLdIqSources.allocated _ _ D q Q C) as (m&[Z _]&_).
 pose proof (PipelineEpochBootQueue.arrived _ _ _ _ _ Y B Z) as V.
 exists u. split;[|exact T]. split;[exact V|].
 destruct (Nat.eq_dec (S u) a) as [Y0|Y0];[|lia].
 subst a. exact (PipelineEpochRapid.next _ _ _ _ _ L N Q u (S u) ltac:(lia)
   ltac:(intros x X;destruct (Nat.eq_dec x u) as [->|E];[exact R|replace x with (S u) by lia;exact P]) C F).
Qed.
Theorem first init env s h q k i :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (14<=i<18 /\ k<=h)%nat -> PipelineWriteContest.claimed env s i q k -> (8<=k)%nat.
Proof.
 intros L N Q T C. pose proof (PipelineEpochThird.sent _ _ _ _ q k i L Q T C) as V.
 destruct C as [A [P _]]. destruct (sent_at _ _ _ _ q (Nat.pred k) L N Q ltac:(lia) P V)
   as (u&Z&_). lia.
Qed.
End PipelineEpochBoot.
