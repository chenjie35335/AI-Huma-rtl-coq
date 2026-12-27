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

From Huma Require Import HumaDutPipelineEpochWitness HumaDutPipelineEpochExact HumaDutPipelineStoreEpoch.
Module PipelineEpochIssued.
Import PipelineEpochWitness StateNextProducer PipelineWriteFault.
Definition confirmed env s q j:=exists k r i l,
 ordered env s q j k r i l /\ tracked s q j i k /\ tracked s q j l r /\
 (45<=r)%nat /\ pattern env s q k r i /\ earliest env s q k r i /\
 PipelineEpochLimit.bounds env s q i k r /\ PipelineEpochForty.cost s q i k r /\
 PipelineEpochBank.burden s i k j /\ PipelineEpochBank.burden s l r j.
Lemma measure init env s q j :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 witness env s q j -> confirmed env s q j.
Proof.
 intros L N Q (k&r&i&l&W&X&Z&A&B&C).
 pose proof (PipelineEpochLimit.measured _ _ _ _ _ _ _ _ _ L N Q W X) as M.
 pose proof W as ([I0 [U [_ [_ J]]]]&F&G&H&D0&_).
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ L I0 X F (proj1 H)) as A0.
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ L U Z G (proj1 D0)) as A1.
 exists k,r,i,l.
 refine (conj W (conj X (conj Z (conj A (conj B (conj C (conj M (conj _ (conj A0 A1))))))))).
 destruct M as (m&R0&E&L0&_). exists m. refine (conj R0 (conj E (conj L0 _))).
 destruct (PipelineEpochCost.count _ _ _ _ (13*Z.to_nat m)%nat A0 ltac:(lia)) as (xs&H0&H1&Y0).
 exists xs. split;[exact H0|]. split;[exact H1|].
 intros z W0. destruct (Y0 z W0) as [T0 E0]. split;[lia|exact E0].
Qed.
Lemma from_banks init env s q j :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteResource.banks s q (S j) -> PipelineWriteCurrent.all_live (fst(s(S j))) q ->
 confirmed env s q j.
Proof. intros L N Q B A. exact (measure _ _ _ _ _ L N Q (PipelineEpochWitness.from_banks _ _ _ _ _ L N Q B A)). Qed.
Lemma history env s q j : confirmed env s q j -> PipelineStoreEpoch.history env s q j.
Proof. intros (k&r&i&l&O&_&_&_&_&_&R). exists k,r,i,l. exact (conj O R). Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ mismatch s p n a x y \/
 (46<=p)%nat /\ exists j q,p=S(S j) /\ collision s p n a x y q /\
 PipelineWriteResource.exposure env s q (S j) /\ PipelineWriteStall.schedule env s q (S j) /\
 PipelineWriteCurrent.all_live (fst(s(S j))) q /\ confirmed env s q j).
Proof.
 intros L N T A X Y.
 destruct (PipelineEpochExact.compare _ _ _ _ _ _ _ _ _ _ L N T A X Y)
   as [D [E|[M|[_ (j&q&J&F&O&S0&U&_)]]]].
 - exact (conj D (or_introl E)).
 - exact (conj D (or_intror (or_introl M))).
 - split;[exact D|]. right;right.
   pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
   assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros b c H;apply N;lia).
   pose proof F as (_&_&_&_&Q&_).
   assert (H:confirmed env s q j).
   { destruct O as (k0&r0&i0&l0&t&u&_&_&_&_&_&_&_&_&_&B).
     exact (from_banks _ _ _ _ _ P NA Q B U). }
   split;[destruct H as (k&r&i&l&([_ [_ [_ [_ R]]]]&_)&_&_&B&_);lia|].
   exists j,q. exact (conj J (conj F (conj O (conj S0 (conj U H))))).
Qed.
End PipelineEpochIssued.
