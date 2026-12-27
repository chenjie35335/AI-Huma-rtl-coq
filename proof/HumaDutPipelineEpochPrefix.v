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

Module PipelineEpochPrefix.
Definition mark k y:=(k+3+5*y)%nat.
Lemma between env s q k m a b :
 schedule env s q k m -> (a<=b)%nat -> Z.of_nat b<=8*m ->
 2*Z.of_nat (b-a)<=count s q (mark k a) (mark k b).
Proof.
 intros W. induction b as [|b IH];intros T U.
 - replace a with O by lia. unfold count. lia.
 - destruct (Nat.eq_dec a (S b)) as [->|V];[unfold count;lia|].
   specialize (IH ltac:(lia) ltac:(lia)).
   destruct (W b ltac:(lia)) as [A [F _]].
   pose proof (PipelineEpochRapid.fresh _ _ _ A) as X.
   pose proof (PipelineEpochRapid.issued _ _ _ F) as Y.
   set (c:=(k+5+5*b)%nat) in *.
   pose proof (range s q (mark k b) c ltac:(unfold mark,c;lia)) as J.
   pose proof (range s q (S c) (c+2)%nat ltac:(lia)) as G.
   replace (mark k (S b)) with (S (c+2)) by (unfold mark,c;lia).
   unfold count in *. cbn [total] in G |- *. lia.
Qed.
Lemma exact_mark env s q k m y :
 schedule env s q k m -> count s q k (k+3+5*Z.to_nat (8*m))%nat=16*m ->
 Z.of_nat y<=8*m -> count s q k (mark k y)=2*Z.of_nat y.
Proof.
 intros W E Y.
 pose proof (between _ _ _ _ _ O y W ltac:(lia) Y).
 pose proof (between _ _ _ _ _ y (Z.to_nat (8*m)) W ltac:(lia) ltac:(lia)).
 pose proof (range s q k (mark k O) ltac:(unfold mark;lia)).
 fold (mark k (Z.to_nat (8*m))) in E. unfold count in *. lia.
Qed.
Theorem prior_distance init env s h q k v n :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (1<v<k /\ k<=h)%nat -> (forall u,(v<=S u<=k)%nat -> MatchDecodeBus.powered (env u)=true) ->
 sent s q (Nat.pred v)=true -> count s q v k=2*n -> 5*n<=Z.of_nat (k-v).
Proof.
 intros L N Q T P V E. destruct v as [|v];[lia|]. cbn [Nat.pred] in V.
 destruct (Z_le_gt_dec (5*n) (Z.of_nat (k-S v))) as [D|D];[exact D|].
 assert (H:PipelineEpochFive.held s q v k).
 { intros x T0 M. exact (PipelineEpochNonempty.safe _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S(S(S x))) L ltac:(lia)) ltac:(intros a b W;apply N;lia)
     ltac:(lia) Q (P x ltac:(lia)) (P (S x) ltac:(lia)) M). }
 pose proof (PipelineEpochFive.capacity _ _ _ _ _ L N Q (Z.to_nat n) v k
   ltac:(lia) ltac:(intros;apply P;lia) H).
 pose proof (PipelineEpochRapid.issued _ _ _ V). unfold count in *. cbn [total] in E. lia.
Qed.
End PipelineEpochPrefix.
