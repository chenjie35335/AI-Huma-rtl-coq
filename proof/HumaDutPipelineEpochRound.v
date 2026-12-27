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

From Huma Require Import HumaDutPipelineEpochPorts.
Import PipelineEpochPorts.
Module PipelineEpochRound.
Definition limit env s q k r i a:=exists xs ps,NoDup xs /\ NoDup (i::ps) /\
 Z.of_nat (List.length xs+List.length ps)=spent s q a r /\
 (List.length ps<=3 /\ 50<=r-k+List.length xs+List.length ps /\ 47<=r-k+List.length xs)%nat /\
 (forall x,In x xs -> direct s q a (Nat.pred r) x) /\
 (forall p,In p ps -> other env s q k i a (Nat.pred r) p).
Lemma window init env s j q k r i l a :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k -> count s q k r=16 ->
 (k<=a<r)%nat -> stalled env s q k a -> detail s q k a r i ->
 limit env s q k r i a.
Proof.
 intros L N Q O Tr E T Y D.
 destruct O as ([I [J [_ [K R]]]]&X&_&Src&Src2&_).
 assert (Power:forall v,(a<=v<r)%nat -> MatchDecodeBus.powered (env v)=true).
 { intros v T0. exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ v L I X (proj1 Src) ltac:(lia)). }
 pose proof (PipelineEpochThird.sent _ _ _ _ q r l L Q ltac:(lia) (proj1 (proj2 Src2))) as R0.
 pose proof (PipelineEpochRapid.issued s q (Nat.pred r) R0) as H.
 destruct Y as (w&_&_&_&C&_&F).
 assert (G:evidence env s q k i a (Nat.pred r)).
 { apply (gather init env s j q k i a (Nat.pred r) L Q ltac:(lia)).
   intros x T0 B.
   pose proof (PipelineEpochRapid.separate _ _ _ _ _ L N Q a x
     ltac:(lia) ltac:(intros;apply Power;lia) C B) as Gap.
   split;[exact Gap|].
   destruct (PipelineEpochRapid.hit _ _ _ B) as [_ [S0 A0]].
   pose proof (PipelineEpochFast.reply _ _ _ _ q (x-3)%nat L N Q ltac:(lia)
     ltac:(intros;apply Power;lia) S0
     ltac:(replace (x-3+3)%nat with x by lia;exact A0)) as P.
   refine (selected init env s j q k i (x-3)%nat L N Q I Tr ltac:(lia) _ S0 P).
   right. pose proof (range s q (S (x-3)) (Nat.pred r) ltac:(lia)) as V.
   destruct r as [|r];[lia|]. cbn [Nat.pred] in V,H. unfold count in V,E |- *. cbn [total] in E. lia. }
 destruct G as (xs&ps&H0&H1&H2&H3&A&B).
 destruct D as (u&m&U&_&_&M&E0&_&Cost&_).
 exists xs,ps. split;[exact H0|]. split;[exact H1|]. split;[exact H2|]. split;[unfold spent in Cost;lia|auto].
Qed.
Theorem required init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k -> (r-k<80)%nat ->
 exists a,(k<=a<r)%nat /\ quiet s q k a /\
 (past env s q i k a \/
  ((43<=r-k)%nat /\ stalled env s q k a /\ detail s q k a r i /\ limit env s q k r i a)).
Proof.
 intros L N Q O Tr T.
 destruct (necessary _ _ _ _ _ _ _ _ _ L N Q O Tr) as (a&U&W&[E|[Y D]]).
 - exists a. auto.
 - exists a. split;[exact U|]. split;[exact W|]. right.
   pose proof D as (u&m&_&_&_&M&E&A&_). pose proof Y as (v&_&_&_&_&_&B).
   split;[lia|]. split;[exact Y|]. split;[exact D|].
   exact (window _ _ _ _ _ _ _ _ _ _ L N Q O Tr ltac:(lia) U Y D).
Qed.
End PipelineEpochRound.
