From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutStqFastTypeQPlain HumaDutWbRobRetained HumaDutStateNextProducer HumaDutCsrPathIqLoadResult
 HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineL1Rank HumaDutPipelineL1Slots HumaDutPipelineL1Unique
 HumaDutPipelineWriteEvidence HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutNpcDeepLdAg HumaDutLdOwnerRead HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineLoadPending
 HumaDutPipelineWriteConflict HumaDutNpcDeepLdIqLsuConsistent.
From Huma Require Import HumaDutPipelineLoadEqual HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineStoreResidency
 HumaDutPipelineWriteResource HumaDutPipelineStoreRound HumaDutPipelineStoreWinner
 HumaDutPipelineWriteClass HumaDutPipelineWriteCurrent HumaDutPipelineEpochIssued
 HumaDutPipelineEpochMixed.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineEpochCost
 HumaDutPipelineEpochBank HumaDutPipelineEpochBoot HumaDutPipelineRetryEntry
 HumaDutPipelineRetryCause HumaDutPipelineRetryLower HumaDutPipelineRetryBank
 HumaDutNpcDeepLdIqS2Bank HumaDutLoadCore HumaDutPipelineEpochPressure
 HumaDutPipelineWriteQuota HumaDutPipelineRetryPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineWriteHistory HumaDutPipelineWriteStampSource.
Module PipelineEpochService.
Import PipelineRetryEntry PipelineEpochBank LoadLogic WbRobRetained.
Definition ready st i:=negb (flag st (ReadZero.id (PipelineRetryPins.key i))).
Definition busy (s:nat->IFF) i k t:=
 let st:=fst(s t) in let b:=PipelineEpochBank.bank s i k in
 (Nat.eqb i 17 && flag st 177400) ||
 ((NpcDeepLdIqS2Bank.bank st i =? b) && ready st i && issue (fst(s(S t))) i &&
 ((flag st 185496 && flag st 177699 && (pick st 4 PipelineRetryBank.fillrow =? b)) ||
 existsb (fun l=> pending st l && ready st l && (NpcDeepLdIqS2Bank.bank st l =? b)) (seq 14 (i-14)))).
Lemma detect s i k t:contention s i k t -> busy s i k t=true.
Proof.
 unfold busy,ready,contention;cbv zeta.
 intros [[E [T _]]|[E R]];apply orb_true_iff.
 - left. apply andb_true_iff. split;[now apply Nat.eqb_eq|exact T].
 - right. rewrite !andb_true_iff, Z.eqb_eq, negb_true_iff.
   destruct R as [[[[A [_ B]] [C [D _]]] F]|[[A [B _]] (l&H&P&K&F)]].
   + refine (conj (conj (conj E A) B) _). apply orb_true_iff;left.
     rewrite !andb_true_iff,Z.eqb_eq. tauto.
   + refine (conj (conj (conj E A) B) _). apply orb_true_iff;right.
     apply existsb_exists. exists l. split;[apply in_seq;lia|].
     rewrite !andb_true_iff,negb_true_iff,Z.eqb_eq. exact (conj (conj P K) F).
Qed.
Definition run (s:nat->IFF) i k n:=
 issue (fst(s k)) i && forallb (fun t=>pending (fst(s t)) i) (seq k n) &&
 forallb (fun a=>existsb (busy s i k) (seq a 3)) (seq k (n-3)).
Lemma density s i k j n:burden s i k j -> (k+3*n<=j)%nat ->
 (n<=List.length (filter (busy s i k) (seq k (3*n))))%nat.
Proof.
 intros B T. destruct (PipelineEpochCost.count _ _ _ _ _ B T) as (xs&D&E&X).
 rewrite <- E at 1. apply NoDup_incl_length;[exact D|].
 intros t H. destruct (X t H) as [R C].
 apply filter_In. split;[apply in_seq;lia|now apply detect].
Qed.
Definition costly s i k n:=run s i k (S (3*n))=true /\
 (n<=List.length (filter (busy s i k) (seq k (3*n))))%nat.
Lemma window init env s q i k j n:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteHistory.trail s i q k (S j) -> PipelineWriteStampSource.tracked s q j i k ->
 burden s i k j -> (k+3*n<=j)%nat -> costly s i k n.
Proof.
 intros L I T Tr B J. split;[|exact (density _ _ _ _ _ B J)].
 unfold run. rewrite !andb_true_iff. split.
 - split;[apply (proj1 Tr);lia|]. apply forallb_forall. intros t R. apply in_seq in R.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exact (PipelineRetryCause.occupancy _ _ H _ _ I (proj2 (proj2 T) t ltac:(lia))).
 - apply forallb_forall. intros a R. apply in_seq in R.
   destruct (B a ltac:(lia)) as (t&V&C).
   apply existsb_exists. exists t. split;[apply in_seq;lia|now apply detect].
Qed.
Definition delay (s:nat->IFF) j:=exists i k,(14<=i<18)%nat /\
 (((48<=k /\ k+39<=j)%nat /\ costly s i k 13) \/
  ((8<=k /\ k+42<=j)%nat /\ costly s i k 14)).
Lemma necessary init env s j q:
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineLoadHazard.wraps env s j q -> delay s j.
Proof.
 intros L N Q (_&_&_&(k&r&i&l&O&Tr&_&_&X&_&_&(m&M&_&G&_)&B&_)&_).
 destruct O as ([I [_ [_ [K R]]]]&_&_&D&_).
 pose proof (PipelineEpochBoot.first _ _ _ _ q k i L N Q ltac:(lia) (proj1 (proj2 D))) as Start.
 exists i,k. split;[exact I|].
 destruct X as (a&_&_&[[(p&u&V&_&(_&_&C&_)&_&z&Z0&_&Z1) _]|[Y _]]).
 - pose proof (PipelineEpochBoot.first _ _ _ _ q u p L N Q ltac:(lia) C) as U.
   left. split;[lia|exact (window _ _ _ _ _ _ _ 13%nat L I (proj1 D) Tr B ltac:(lia))].
 - right. split;[lia|exact (window _ _ _ _ _ _ _ 14%nat L I (proj1 D) Tr B ltac:(lia))].
Qed.
Definition screened (s:nat->IFF) h:=forall j q,(S(S j)<h)%nat -> 0<=q<64 ->
 PipelineLoadEqual.different (fst(s(S(S j)))) q -> ~delay s j.
Theorem clean init env s h:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (forall j q,(S(S j)<h)%nat -> 0<=q<64 -> ~PipelineLoadHazard.incident env s j q) ->
 screened s h -> PipelineLoadHazard.clean env s h.
Proof.
 intros L N A F j q T Q. split;[exact (A j q T Q)|].
 intros W D. apply (F j q T Q D).
 exact (necessary _ _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros a b R;apply N;lia) Q W).
Qed.
End PipelineEpochService.
