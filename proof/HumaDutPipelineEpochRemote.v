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

From Huma Require Import HumaDutPipelineEpochBuffer.
Module PipelineEpochRemote.
Definition launch (s:nat->IFF) q p t:=PipelineWriteFeedback.launch (fst(s t)) (fst(s(S t))) p q.
Definition local_ s q t:=exists p,(14<=p<18)%nat /\ PipelineWriteRsMux.response (fst(s(S t))) q p /\ launch s q p t.
Definition earlier env s q k i t p:=(14<=p<18 /\ p<>i)%nat /\
 PipelineWriteRsMux.response (fst(s(S t))) q p /\ ~launch s q p t /\
 exists v,(1<v<k)%nat /\ normal env s q p v (S t) /\ tracked s q t p v /\ lap40 s q v (S t).
Lemma decidable s q p t:launch s q p t \/ ~launch s q p t.
Proof.
 unfold launch,PipelineWriteFeedback.launch. destruct (flag _ _), (NpcDeepLdIqLsuPairs.valid _ _),
   (Z.eq_dec (NpcDeepLdIqLsuPairs.address (fst(s(S t))) p) q);tauto || (right;intros [A [B C]];congruence).
Qed.
Lemma selected init env s j q k i t:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 -> (14<=i<18)%nat ->
 tracked s q j i k -> (k<=S t<S j )%nat -> ((S t<k+40)%nat \/ count s q k (S t)<16) -> sent s q t=true -> prompt env s q t ->
 local_ s q t \/ exists p,earlier env s q k i t p.
Proof.
 intros L N Q I Tr T T0 H0 [_ (p&P&E&W)].
 destruct (decidable s q p t) as [A|A].
 - left. exists p. auto.
 - right. exists p. split.
   + split;[exact P|]. intro H. subst p. exact (A (PipelineEpochConcurrent.busy init env s j q k i t L Q I Tr ltac:(lia) E)).
   + split;[exact E|]. split;[exact A|].
     pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
     destruct (PipelineEpochBuffer.prior _ _ _ _ _ _ U P E) as [(v&D&R)|[_ [_ [_ X]]]].
     2:{ exact (False_rect _ (A X)). }
     pose proof D as (_&[V _]&C&_&Y&G).
     destruct (Nat.eq_dec v (S t)) as [->|Z].
     * exact (False_rect _ (A (proj2 (proj2 C)))).
     * pose proof (PipelineEpochThird.gap _ _ _ _ q v (S t) L N Q ltac:(lia) G Y
         (PipelineEpochThird.sent _ _ _ _ q v p L Q ltac:(lia) C) H0) as W0.
       exists v. split;[|auto]. destruct W0 as (m&M&E0&R0).
       destruct (lt_dec v k) as [D0|D0];[lia|]. pose proof (range s q k v ltac:(lia)).
       unfold count in *. lia.
Qed.
Lemma step init env s j q k i t:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 -> (14<=i<18)%nat ->
 tracked s q j i k -> (k<=S t<S j /\ S t<k+40)%nat -> sent s q t=true -> prompt env s q t ->
 local_ s q t \/ exists p,earlier env s q k i t p.
Proof.
 intros L N Q I Tr T. apply (selected init env s j q k i t L N Q I Tr (proj1 T) (or_introl (proj2 T))).
Qed.
Lemma distinct init env s j q k i t u p:
 DutTrace.legal init env s (S j) -> 0<=q<64 -> (k<=S t /\ t<u /\ u<=j)%nat ->
 earlier env s q k i t p -> earlier env s q k i u p -> False.
Proof.
 intros L Q T [[P _] [E [B _]]] [_ [_ [_ (v&V&_&G&_)]]].
 exact (B (PipelineEpochConcurrent.busy init env s u q v p t (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) Q P G ltac:(lia) E)).
Qed.
End PipelineEpochRemote.
