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

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIssue HumaDutFrontRetired HumaDutNpcDeepTagUnited.

Import NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqClash.

From Huma Require Import HumaDutPipelineCoverage.
From Huma Require Import HumaDutStqFastGate HumaDutStqDataMerge HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutNpcDeepLdIqAgLive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutCsrPathIqLoadMatch HumaDutStqFastTypeQBHeldWaiting HumaDutCsrPathIqPairUnique
 HumaDutCsrPathIqPairSource HumaDutStateNextProducer HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepLdIqMemory HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdAg HumaDutStateNextRetiredTag
 HumaDutStqFastTypeQBHeldCsr HumaDutStqFastTypeQBHeldBefore HumaDutGprPermit.
Module NpcDeepLdIqAgConflict.
Lemma excludes init env s j i a n z :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 a<>0 ->
 StateNextProducer.issued (fst(s j)) n a z -> (12<=i<16)%nat ->
 StqDataMerge.hit (fst(s j)) a (StqFastGate.feed i)=false.
Proof.
 intros L N A U I. apply not_true_iff_false. intro H.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Y0:MatchDecodeBus.powered (env j)=true).
 { destruct U as [(w&l&r&_&F&_)|(c&e&p&_&F&_)].
   - exact (StqFastTypeQBHeldCsr.powered _ _ _ _ _ P F).
   - exact (StqFastTypeQBHeldBefore.power _ _ _ _ P (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ F))))). }
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. rewrite (GprPermit.reset0 _ _ _ _ L) in Y0. discriminate. }
 pose proof (StateNextRetiredTag.run _ _ _ _ P Y0) as R. clear Y0.
 destruct (NpcDeepLdIqAgLive.owner _ _ _ _ i a L N I H J) as (q&m&Q&S0&B&E&V&C).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as Cov.
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ j n a z L Cov ltac:(lia) A
  (CsrPathIqLoadMatch.memory _ _ _ _ j a L N ltac:(lia) A) U) as [Active T].
 pose proof (CsrPathIqPairUnique.unique _ _ _ _ j n L N ltac:(lia)
   (StqFastTypeQBHeldSeedOwner.rst _ _ R) (CsrPathIqPairSource.active env _ _ _ Active)
   m V (eq_trans C (eq_sym T))) as D. subst m.
 assert (K:StqFastTypeQPlain.no_atomic s j) by (intros t b Y;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P K (FrontRetired.pending _ _ _ _ P K)) as [Dr [_ G]].
 assert (Y:forall b,0<=b<64 -> active s j b).
 { intros b X. exact (NpcDeepLdIssue.maintained _ _ _ _ _ P X Dr G (CsrPathIqLoadPending.closes _ _ _ _ P K)). }
 destruct U as [(w&l&r&M&F&_&Z0&_)|Mem].
 - destruct (proj1 (StqFastTypeQBHeldWaiting.result _ _ _ _ j n w l r L Cov ltac:(lia)
   (conj M (conj F Z0)))) as (k&u&_&Em&_).
   exact (NpcDeepLdIqClash.excluded _ _ _ _ _ _ _ _ L J Q (Y q Q) B E Em).
 - destruct (CsrPathIqLoadResult.selected _ _ _ _ j _ _ _ L N ltac:(lia) Mem) as (_&r&b&X&Y0&F&G0&Z0).
   destruct (Frame.at_edge _ _ _ _ P) as [d O].
   pose proof (NpcDeepLdIqMemory.sent _ _ _ _ O X Y0 F) as Sent.
   pose proof (NpcDeepLdDistinct.exclusive _ _ _ _ _ _ _ L J Q (Y q Q) B E G0
      (Y b G0) (proj1 (andb_prop _ _ Sent)) Z0) as Eq. subst b.
   unfold NpcDeepLdAg.sent in Sent. unfold NpcDeepLdKeep.state in S0. rewrite S0,andb_false_r in Sent. discriminate.
Qed.
End NpcDeepLdIqAgConflict.
