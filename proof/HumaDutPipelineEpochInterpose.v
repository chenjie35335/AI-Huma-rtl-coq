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

Module PipelineEpochInterpose.
Lemma prior_reply init env s j q k i b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> (14<=i<18)%nat -> PipelineEpochRequest.routed env s q j i k -> (i=17%nat -> PipelineEpochRequest.fresh s q j k) -> tracked s q j i k -> (k<=b<S j)%nat ->
 quiet s q k b -> PipelineWriteDc.returned (fst(s b)) q=true -> past env s q i k b.
Proof.
 intros L N Q I Source Fresh Tr T W E. pose proof Source as [[K _] [C _]]. destruct b as [|b];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q E) as [p [P A]].
 assert (Ban:PipelineWriteFeedback.launch (fst(s b)) (fst(s(S b))) p q -> p=i /\ k=S b).
 { intro M. destruct (Nat.eq_dec k (S b)) as [Y|Y].
   - subst k. split;[|reflexivity].
     exact (PipelineWriteContest.one _ _ _ _ L N p i q (S b) ltac:(lia)
       (conj (proj1 K) (conj (proj1 (proj2 C)) M)) C).
   - pose proof (triggered _ _ _ _ q p U Q P M). rewrite (proj2 (W b ltac:(lia))) in H0. discriminate. }
 destruct (prior _ _ _ _ _ _ U P A) as [[u V]|[E0 [_ [G Z]]]].
 2:{ destruct (Ban Z) as [-> Y]. subst k.
     pose proof (PipelineEpochPrior.shared _ _ _ _ _ _ _ L I (PipelineEpochRequest.latest _ _ _ _ _ _ Source (Fresh E0)) Tr ltac:(lia) E0) as O.
     cbn [Nat.pred] in O. congruence. }
 assert (D:p<>i).
 { intro;subst p. destruct (Ban (PipelineEpochConcurrent.busy init env s j q k i b L Q I Tr T A)) as [_ Y].
   subst k. pose proof (absent _ _ _ _ _ _ _ L I Tr ltac:(lia)). pose proof (proj1 V). congruence. }
 pose proof V as (_&[M _]&S0&_&A0&Pw).
 pose proof (sent _ _ _ _ q u p L Q ltac:(lia) S0) as F.
 assert (R:(u<k)%nat).
 { destruct (Nat.lt_ge_cases u k) as [Y|Y];[assumption|].
   destruct (Nat.eq_dec k u) as [<-|Z].
   - exfalso;apply D. exact (PipelineWriteContest.one _ _ _ _ L N p i q k ltac:(lia) S0 C).
   - rewrite (proj2 (W (Nat.pred u) ltac:(lia))) in F. discriminate. }
 pose proof (constant _ _ _ _ q k (S b) L Q ltac:(lia) W) as Y.
 assert (O:age s q u=age s q k) by (rewrite <-Y;exact A0).
 exists p,u. split;[lia|]. split;[exact A|]. split;[exact V|]. split;[exact O|].
 exact (gap _ _ _ _ q u k L N Q ltac:(lia) ltac:(intros;apply Pw;lia) O F
  (sent _ _ _ _ q k i L Q ltac:(lia) C)).

Qed.
Lemma first init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 (14<=i<18 /\ 14<=l<18 /\ 1<k<r /\ r<=S j)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineEpochRequest.routed env s q j i k ->
 PipelineWriteContest.claimed env s l q r -> (i=17%nat -> PipelineEpochRequest.fresh s q j k) -> tracked s q j i k ->
 exists t,(k<=t<r)%nat /\ quiet s q k t /\ (past env s q i k t \/ stalled env s q k t).
Proof.
 intros L N Q [I [J [K R]]] X Src C2 Fresh Tr.
 assert (Power:forall u,(k<=S u<=S j)%nat -> MatchDecodeBus.powered (env u)=true).
 { intros u U;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ u L I X (proj1 Src) U). }
 pose proof (proj1 (proj2 Src)) as Claim.
 destruct (PipelineWriteContest.dc _ _ _ _ L N i q k ltac:(lia) Q Claim) as [V C].
 pose proof (proj1 (PipelineWriteContest.dc _ _ _ _ L N l q r ltac:(lia) Q C2)) as V2.
 destruct (PipelineWriteCross.earlier s k r q
   (PipelineWriteWindow.crossing _ _ _ _ L N k r q ltac:(lia) Q V C V2)) as (t&T&A&Stable).
 assert (W:quiet s q k t).
 { intros b B. split.
   - destruct (LdOwnerUpdate.allocated _ _) eqn:E;[exfalso;exact (Stable b B (or_intror E))|reflexivity].
   - destruct (PipelineEpochStep.launch _ _) eqn:E;[|reflexivity].
     destruct (Nat.eq_dec b k) as [->|Z].
     + pose proof (PipelineEpochThird.sent _ _ _ _ q k i L Q ltac:(lia) Claim) as Prev.
       destruct k as [|k];[lia|]. cbn [Nat.pred] in Prev.
       pose proof (PipelineEpochGap.spacing _ _ _ k q (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia))
         ltac:(intros a c F;apply N;lia) ltac:(lia) Q (Power k ltac:(lia)) (Power (S k) ltac:(lia))) as U.
       unfold pulse in U. rewrite E,Prev in U.
       destruct (LdOwnerUpdate.allocated (fst(s k)) q),(LdOwnerUpdate.allocated (fst(s(S k))) q);cbn [Z.b2z] in U;lia.
     + destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L ltac:(lia))) as [d H].
       destruct (PipelineEpochLaunch.source _ _ _ H Q E) as (z&F&M&G).
       pose proof (PipelineEpochResident.occupied _ _ _ _ z
         (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia))
         ltac:(intros a c U;apply N;lia) ltac:(lia) F M) as U.
       unfold NpcDeepLdIqLsuPairs.index in U. rewrite G in U.
       assert (Busy:NpcDeepLdState.busy (fst(s b)) q=true).
       { unfold NpcDeepLdState.busy. rewrite negb_true_iff,Z.eqb_neq. unfold NpcDeepLdKeep.state in U. lia. }
       destruct (PipelineWriteWindow.walk _ _ _ _ L N k b q ltac:(lia) Q (or_intror (conj V C)) Busy)
         as [(a&J0&M0)|[_ W0]].
       * exfalso;exact (Stable a ltac:(lia) M0).
       * specialize (W0 ltac:(lia)). lia. }
 exists t. split;[exact T|]. split;[exact W|]. destruct A as [A|A].
 - left. exact (prior_reply init env s j q k i t L N Q I Src Fresh Tr ltac:(lia) W A).
 - right. destruct (PipelineWriteKilled.forced _ _ _ _ k t q L N ltac:(lia) Q V C Stable A) as (u&G&[B|B]).
   + pose proof (Power u ltac:(lia)) as P.
     pose proof (PipelineWriteService.limit _ _ _ _ q u t L N Q ltac:(lia) P A B) as F.
     exists u. refine (conj G (conj B (conj P (conj A (conj F _))))).
     destruct F as (a&f&c&[Y0 _]&_&F&_). lia.
   + rewrite (Power u ltac:(lia)) in B. discriminate.

Qed.
End PipelineEpochInterpose.
