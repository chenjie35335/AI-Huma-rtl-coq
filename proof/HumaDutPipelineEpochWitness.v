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

From Huma Require Import HumaDutPipelineEpochPattern HumaDutPipelineEpochFast.
Import PipelineEpochFast PipelineEpochPattern.

From Huma Require Import HumaDutPipelineEpochRemote.
Import PipelineEpochRemote.

From Huma Require Import HumaDutPipelineEpochPorts HumaDutPipelineEpochRound HumaDutPipelineEpochLimit HumaDutPipelineWriteStall.

Module PipelineEpochWitness.
Definition pattern env s q k r i:=
 exists a,(k<=a<r)%nat /\ quiet s q k a /\
 ((past env s q i k a /\ (42<=k /\ 82<=r)%nat) \/
  ((43<=r-k)%nat /\ stalled env s q k a /\ detail s q k a r i /\
    (count s q k r=16 -> PipelineEpochRound.limit env s q k r i a))).
Definition earliest env s q k r i:=(r-k<=43)%nat ->
 ((42<=k /\ 82<=r)%nat /\ exists a,(k<=a<r)%nat /\ quiet s q k a /\ past env s q i k a) \/
 ((r-k=43)%nat /\ NpcDeepLdFlush.killed (fst(s k)) q=true /\
 (PipelineWriteCount.need s k q<=6)%nat /\ schedule env s q k 1).
Lemma duration env s q k r i a :
 past env s q i k a -> (40<=r-k)%nat -> (42<=k /\ 82<=r)%nat.
Proof. intros (p&u&V&_&_&_&m&M&_&W) T. lia. Qed.
Theorem derive init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k ->
 (45<=r)%nat /\ pattern env s q k r i /\ earliest env s q k r i.
Proof.
 intros L N Q O Tr.
 destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (m&M&E&B).
 assert (K:(1<k<r)%nat) by exact (proj1 (proj2 (proj2 (proj2 (proj1 O))))).
 assert (H:pattern env s q k r i).
 { destruct (necessary _ _ _ _ _ _ _ _ _ L N Q O Tr) as (a&U&W&[P|[Y D]]).
   - exists a. split;[exact U|]. split;[exact W|]. left. split;[exact P|exact (duration _ _ _ _ r _ _ P ltac:(lia))].
   - exists a. split;[exact U|]. split;[exact W|]. right.
     pose proof D as (u&x&_&_&_&X0&X1&X2&_). pose proof Y as (v&_&_&_&_&_&F).
     split;[lia|]. split;[exact Y|]. split;[exact D|].
     intro R. exact (PipelineEpochRound.window _ _ _ _ _ _ _ _ _ _ L N Q O Tr R U Y D). }
 split;[destruct H as (a&_&_&[[_ Z]|[Z _]]);lia|].
 split;[exact H|]. intro T.
 destruct (PipelineEpochPattern.minimum _ _ _ _ _ _ _ _ _ L N Q O Tr T) as [(a&U&W&P)|Z].
 - left. split;[exact (duration _ _ _ _ r _ _ P ltac:(lia))|exists a;auto].
 - right. exact Z.
Qed.
Definition witness env s q j:=exists k r i l,
 ordered env s q j k r i l /\ tracked s q j i k /\ tracked s q j l r /\
 (45<=r)%nat /\ pattern env s q k r i /\ earliest env s q k r i.
Lemma from_banks init env s q j :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteResource.banks s q (S j) -> PipelineWriteCurrent.all_live (fst(s(S j))) q ->
 witness env s q j.
Proof.
 intros L N Q B A. destruct (histories _ _ _ _ _ L N B A) as (k&r&i&l&O&X&Y).
 exists k,r,i,l. exact (conj O (conj X (conj Y (derive _ _ _ _ _ _ _ _ _ L N Q O X)))).
Qed.
End PipelineEpochWitness.
