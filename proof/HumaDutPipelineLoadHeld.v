From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutNpcDeepLdIssue HumaDutFrontRetired HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutNpcDeepLdIqClash.

From Huma Require Import HumaDutPipelineCoverage.
From Huma Require Import HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutCsrPathIqLoadMatch
 HumaDutStqFastTypeQBHeldWaiting HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource
 HumaDutStateNextProducer HumaDutNpcDeepLdIqMemory HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdAg
 HumaDutStateNextRetiredTag HumaDutStqFastTypeQBHeldCsr HumaDutStqFastTypeQBHeldBefore
 HumaDutGprPermit.
From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutNpcDeepLdIqLsuClean
 HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdIqLsuPriority HumaDutLdOwnerRead.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobHistory HumaDutWbRobNonzero
 HumaDutWbRobGeneration HumaDutCsrPathIqPairJoin HumaDutStqFastTypeQBHeldSeedExclusive
 HumaDutStqFastTypeQBWakePending HumaDutWbRobTransition HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutPipelineWriteConflict HumaDutRobDoneHistory HumaDutCsrPathCompletion HumaDutWbRobCommit.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import HumaDutGuard HumaDutExLoadReplay HumaDutNpcDeepLdIqLsuStable
 HumaDutStqFastHistory HumaDutArbResults.
Module PipelineLoadHeld.
Import WbRobRetained StateNextProducer CsrPathIqPairSource.
Section LocalTag.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j k n:nat) (a z:Z).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQPlain.no_atomic s (S j).
Hypothesis T:(0<k<j)%nat.
Hypothesis A:a<>0.
Hypothesis Z0:recorded_tag (fst(s j)) n=a.
Hypothesis X:mem_result (fst(s k)) n a z.
Hypothesis U:unallocated s k j n.
Hypothesis R:forall p,(k<=p<j)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 /\ LoadLogic.flag (fst(s p)) 89879=false /\
 RobRecover.resident (fst(s(S p))) n.
Lemma later p m y:(k<=p<j)%nat -> issued (fst(s p)) m a y -> m=n.
Proof.
 intros P Y. pose proof (FrontRetired.pending _ _ _ _ L N) as B.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N B)) as D.
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as C.
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ k n a z L C ltac:(lia) A
   (CsrPathIqLoadMatch.memory _ _ _ _ k a L N ltac:(lia) A) (or_intror X)) as [Active Eq].
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p m a y L C ltac:(lia) A
   (CsrPathIqLoadMatch.memory _ _ _ _ p a L N ltac:(lia) A) Y) as [Act Eq'].
 destruct (source _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia)) ltac:(intros v W;apply D;lia) ltac:(lia)
   (active env _ _ _ Active)) as (u&l&h&H).
 destruct (source _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) ltac:(intros v W;apply D;lia) ltac:(lia)
   (active env _ _ _ Act)) as (v&b&r&K).
 rewrite Eq in H. rewrite Eq' in K.
 pose proof (StqFastTypeQBHeldSeedOwner.rst _ _ (proj1 (R p P))) as Run.
 pose proof (proj1 (proj1 Active)) as J.
 pose proof (proj1 (WbRobHistory.tags _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(exact (Nat.lt_le_incl _ _ (proj2 T))) J U ltac:(congruence)) p ltac:(lia)) as Tag.
 rewrite Z0 in Tag.
 destruct H as [(t&d&[[D0 [F G]] Iss]&S0&[[W [RR UU]] En]&Sa) Grant].
 pose proof (proj1 S0) as Time.
 refine (proj1 (CsrPathIqPairJoin.join _ _ _ _ p p m n v b r u l h a L N B ltac:(lia)
   Run Run Eq' Tag A K _)).
 split;[|exact Grant]. exists t,d. split.
 - split;[|exact Iss]. split;[lia|]. split;[exact F|].
   intros w I. destruct (lt_dec w k);[apply G|apply U];lia.
 - split;[exact S0|]. split;[|exact Sa]. split;[|exact En]. split;[lia|].
   split;intros w I;destruct (lt_dec w k).
   + apply RR;lia.
   + apply R;lia.
   + apply UU;lia.
   + apply U;lia.
Qed.
Hypothesis Done:WbRobEdge.ready (fst(s(S k))) n.
Lemma single p m y:(k<=p<j)%nat -> issued (fst(s p)) m a y ->
 p=k /\ m=n /\ (z=y \/ PipelineWriteConflict.clash (fst(s k)) n).
Proof.
 intros P Y. pose proof (later p m y P Y) as ->.
 destruct (Nat.eq_dec p k) as [->|Ne].
 - split;[reflexivity|]. exact (PipelineWriteConflict.compare _ _ _ _ a n n z y
      (prefix _ _ _ _ (S k) L ltac:(lia)) ltac:(intros t l E;apply N;lia) A (or_intror X) Y).
 - exfalso. destruct Y as [Y|Y].
   + refine (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ p k n a y z L
      (proj2 (PipelineCoverage.combined _ _ _ _ L N)) ltac:(lia) _ Y X).
     rewrite Nat.min_r,Nat.max_l by lia. intros r E. apply U;lia.
   + pose proof (StqFastTypeQBWakePending.memory _ _ _ _ p _ _ _ L N ltac:(lia) Y) as Wait.
     pose proof (preserve _ _ _ (S k) j n (DutEdge.previous _ _ _ _ L) ltac:(lia)
       (StateNextProducer.bound _ _ _ _ (or_intror X))
       (fun r E=>U r ltac:(lia)) Done p ltac:(lia)) as G.
     unfold WbRobEdge.ready in G. congruence.
Qed.
Theorem result:
 LoadLogic.flag (fst(s j)) PhysicalGuard.running=true ->
 ExLoadReplay.replay s a j=z \/ PipelineWriteConflict.clash (fst(s k)) n.
Proof.
 intro Pow. pose proof (DutEdge.previous _ _ _ _ L) as L0.
 assert (Active:StqFastHistory.active s k j).
 { intros p B. destruct (Nat.eq_dec p j) as [->|Ne];[exact Pow|].
   exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 (R p ltac:(lia)))). }
 assert (Present:In z (ArbResults.results (fst(s k)) a)).
 { rewrite (ExLoadReplay.replace_results _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))).
   exact (NpcDeepLdIqLsuStable.present _ _ _ _ X). }
 destruct (Exists_dec (fun v=>z<>v) (ArbResults.results (fst(s k)) a) (fun v=>match Z.eq_dec z v with left E=>right (fun U=>U E) |right E=>left E end)) as [W|W].
 - right. apply Exists_exists in W as [v [I B]].
   destruct (origin _ _ _ _ a v (prefix _ _ _ _ k L ltac:(lia)) A I) as [m Y].
   destruct (single k m v ltac:(lia) Y) as [_ [_ [E|E]]];[contradiction|exact E].
 - left. rewrite <-(ExLoadReplay.replace_replay _ _ _ _ _ L0).
   refine (NpcDeepLdIqLsuStable.value s k a j z (proj2 T) Active Present _).
   intros p y P I. destruct (origin _ _ _ _ a y (prefix _ _ _ _ p L ltac:(lia)) A I) as [m Y].
   destruct (single p m y P Y) as [-> _]. destruct (Z.eq_dec y z);[assumption|].
   exfalso. apply W. apply Exists_exists. exists y. split;congruence.
Qed.
End LocalTag.
End PipelineLoadHeld.
