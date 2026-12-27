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

From Huma Require Import HumaDutPipelineEpochOrder.
Import NpcDeepLdIqS2Address PipelineEpochOrder PipelineEpochWinner.

Module PipelineEpochMixed.
Definition pair env s q j i l k r:=
 hazard (fst(s(S j))) q i l /\
 PipelineEpochRequest.routed env s q j i k /\ tracked s q j i k /\
 source env s q j l r /\ tracked s q j l r /\
 bitSlice (physical (fst(s k)) i) 6 10<>bitSlice (physical (fst(s r)) l) 6 10 /\
 age s q k<>age s q r /\
 PipelineEpochBank.burden s i k j /\ PipelineEpochBank.burden s l r j /\
 (quiet s q r (S j) \/ lap40 s q r (S j)) /\
 (charged env s q k i r \/ (charged env s q r l k /\ (51<=S j)%nat)).
Definition clash env s q j:=exists i l k r,pair env s q j i l k r.
Lemma ranked init env s j q i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 hazard (fst(s(S j))) q i l -> exists k r,pair env s q j i l k r.
Proof.
 intros L N Q H. pose proof H as (I&X&A&J&_&Y&B&_).
 assert (I0:(14<=i<18)%nat) by lia.
 destruct (PipelineEpochRequest.route _ _ _ _ _ _ L I0 X) as (k&C&K&E).
 destruct (PipelineWriteStampSource.tracking _ _ _ _ _ _ L J Y B) as (r&D&R).
 pose proof C as ([T _]&C0&_&Z). pose proof D as ([U _]&D0&G&F&M).
 pose proof (NpcDeepLdIqS2Priority.separate _ _ _ _ _ _ _ _ L I0 J ltac:(lia) X Y) as Dist.
 rewrite (NpcDeepLdIqS2Address.bank _ _ I0),(NpcDeepLdIqS2Address.bank _ _ J),Z,F in Dist.
 assert (Age:age s q k<>age s q r).
 { unfold PipelineWriteFault.current in A. apply Z.eqb_neq in A. intro Eq. apply A.
   rewrite <- E,Eq. exact M. }
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ L I0 K X (proj1 C)) as A0.
 pose proof (PipelineEpochBank.period _ _ _ _ _ _ _ L J R Y (proj1 D)) as A1.
 pose proof (PipelineEpochOrder.finish _ _ _ _ q r l L N Q J Y D) as Fin.
 exists k,r.
 refine (conj H (conj C (conj K (conj D (conj R (conj Dist (conj Age (conj A0 (conj A1 (conj Fin _)))))))))).
 destruct (Nat.lt_trichotomy k r) as [P|[P|P]].
 - left. exact (PipelineEpochOrder.earlier _ _ _ _ q k r i l L N Q ltac:(lia) X C D0 ltac:(lia) K Age).
 - subst r. contradiction.
 - right. assert (Dr:PipelineEpochRequest.routed env s q j l r)
      by exact (conj (proj1 D) (conj D0 (conj G F))).
   pose proof (PipelineEpochOrder.earlier _ _ _ _ q r k l i L N Q ltac:(lia) Y Dr C0 (fun _=>M) R (not_eq_sym Age)) as Order.
   split;[exact Order|].
   destruct Fin as [W|(m&M0&E0&B0)].
   + pose proof (PipelineEpochThird.constant _ _ _ _ q r k L Q ltac:(lia) ltac:(intros b V;apply W;lia)). contradiction.
   + destruct Order as (Ord&_&t&J0&W&[[_ V]|[(u&V&_&_&_&_&K0) _]]);[lia|].
     pose proof (PipelineEpochBudget.silent s q r t ltac:(lia) W) as Z0.
     pose proof (PipelineEpochBudget.bound _ _ _ _ q t (S j) m L N Q ltac:(lia)
       ltac:(intros b Y0;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ b L J Y (proj1 D) ltac:(lia)))
       M0 ltac:(unfold count in *;lia)). lia.
Qed.
Theorem mixed init env s j q i l :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 ->
 PipelineWriteClass.mixed (fst(s(S j))) q i l -> clash env s q j.
Proof.
 intros L N Q S0 X. destruct (PipelineEpochWinner.choose _ _ _ _ _ _ _ L Q S0 X) as (z&p&_&Y).
 destruct (ranked _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) N Q Y) as (k&r&P).
 exists z,p,k,r. exact P.
Qed.
End PipelineEpochMixed.
