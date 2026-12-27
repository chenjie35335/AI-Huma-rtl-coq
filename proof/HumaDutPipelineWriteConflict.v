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
Module PipelineWriteConflict.
Import StateNextProducer.
Lemma same init env s j a n m x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 a<>0 -> issued (fst(s j)) n a x -> issued (fst(s j)) m a y -> n=m.
Proof.
 intros L N A U V.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Y0:MatchDecodeBus.powered (env j)=true).
 { destruct U as [(w&l&r&_&F&_)|(c&e&p&_&F&_)].
   - exact (StqFastTypeQBHeldCsr.powered _ _ _ _ _ P F).
   - exact (StqFastTypeQBHeldBefore.power _ _ _ _ P (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ F))))). }
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. rewrite (GprPermit.reset0 _ _ _ _ L) in Y0. discriminate. }
 pose proof (StateNextRetiredTag.run _ _ _ _ P Y0) as R. clear Y0.
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as Cov.
 pose proof (CsrPathIqLoadMatch.memory _ _ _ _ j a L N ltac:(lia) A) as Memory.
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ j n a x L Cov ltac:(lia) A Memory U) as [Active T].
 destruct (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ j m a y L Cov ltac:(lia) A Memory V) as [[B _] D].
 symmetry. exact (CsrPathIqPairUnique.unique _ _ _ _ j n L N ltac:(lia)
   (StqFastTypeQBHeldSeedOwner.rst _ _ R) (CsrPathIqPairSource.active env _ _ _ Active)
   m B (eq_trans D (eq_sym T))).
Qed.
Lemma distinct init env s j a b n x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 int_result (fst(s j)) n a x -> mem_result (fst(s j)) n b y -> False.
Proof.
 intros L N (w&l&r&M&F&_&Z0&_) Mem.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as Cov.
 destruct (proj1 (StqFastTypeQBHeldWaiting.result _ _ _ _ j n w l r L Cov ltac:(lia)
   (conj M (conj F Z0)))) as (k&u&_&Em&_).
 destruct (CsrPathIqLoadResult.selected _ _ _ _ j _ _ _ L N ltac:(lia) Mem) as (J&r0&q&I&Q&G&B&E).
 destruct (Frame.at_edge _ _ _ _ P) as [d O].
 pose proof (NpcDeepLdIqMemory.sent _ _ _ _ O I Q G) as Sent.
 assert (K:StqFastTypeQPlain.no_atomic s j) by (intros t b0 Y;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P K (FrontRetired.pending _ _ _ _ P K)) as [Dr [_ T]].
 exact (NpcDeepLdIqClash.excluded _ _ _ _ _ _ _ _ L J B
   (NpcDeepLdIssue.maintained _ _ _ _ _ P B Dr T (CsrPathIqLoadPending.closes _ _ _ _ P K))
   (proj1 (andb_prop _ _ Sent)) E Em).
Qed.
Lemma arithmetic init env s j a b n x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 int_result (fst(s j)) n a x -> int_result (fst(s j)) n b y -> x=y.
Proof.
 intros L N X Y. pose proof (StateNextProducer.bound _ _ _ _ (or_introl X)) as B.
 destruct X as (w&l&r&M&F&_&Z0&<-). destruct Y as (w'&l'&r'&M'&F'&_&Z1&<-).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ L N)) as Cov.
 destruct (proj1 (StqFastTypeQBHeldWaiting.result _ _ _ _ j n w l r L Cov ltac:(lia)
   (conj M (conj F Z0)))) as (k&u&I&Em&_).
 destruct (proj1 (StqFastTypeQBHeldWaiting.result _ _ _ _ j n w' l' r' L Cov ltac:(lia)
   (conj M' (conj F' Z1)))) as (p&v&G&Em'&_).
 destruct (StqFastTypeQBHeldOneIssue.unique _ _ _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B Em Em') as [_ ->].
 rewrite I in G. inversion G. reflexivity.
Qed.
Import NpcDeepLdIqLsuPriority.
Definition duplicate st q:=exists r u xs,inputs st q=r::u::xs.
Lemma by_lane d st q x y :
 observed d st -> 0<=q<64 ->
 NpcDeepLdIqLsuClean.lane st q x -> NpcDeepLdIqLsuClean.lane st q y ->
 x=y \/ (NpcDeepLdKeep.state st q=9 /\ duplicate st q).
Proof.
 intros H Q X Y.
 destruct (Z.eq_dec (NpcDeepLdKeep.state st q) 9) as [M|M].
 2:{ left. rewrite (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q M X).
     symmetry. exact (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q M Y). }
 destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H X M) as (r&I&U&E&->).
 destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H Y M) as (u&J&V&F&->).
 assert (A:In r (inputs st q)) by (apply filter_In;split;[exact I|unfold matches;rewrite U,E,Z.eqb_refl;reflexivity]).
 assert (B:In u (inputs st q)) by (apply filter_In;split;[exact J|unfold matches;rewrite V,F,Z.eqb_refl;reflexivity]).
 destruct (inputs st q) as [|w [|z xs]] eqn:K;[contradiction| |].
 - left. destruct A as [->|[]];destruct B as [->|[]];reflexivity.
 - right. split;[exact M|]. now exists w,z,xs.
Qed.
Definition clash st n :=
 exists q,0<=q<64 /\ NpcDeepLdAg.sent st q=true /\ LdOwnerRead.index st q=Z.of_nat n /\
 NpcDeepLdKeep.state st q=9 /\ duplicate st q.
Lemma memory init env s j a b n x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 mem_result (fst(s j)) n a x -> mem_result (fst(s j)) n b y ->
 x=y \/ clash (fst(s j)) n.
Proof.
 intros L N X Y.
 destruct (CsrPathIqLoadResult.selected _ _ _ _ j _ _ _ L N ltac:(lia) X) as (J&r&q&I&Q&G&B&E).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d O].
 pose proof (NpcDeepLdIqMemory.sent _ _ _ _ O I Q G) as Sent.
 pose proof (proj1 (andb_prop _ _ Sent)) as Live.
 pose proof (proj2 (NpcDeepLdIqLsuClean.recover _ _ _ _ j _ _ _ q L N ltac:(lia) X B Live E)) as M.
 pose proof (proj2 (NpcDeepLdIqLsuClean.recover _ _ _ _ j _ _ _ q L N ltac:(lia) Y B Live E)) as P.
 destruct (by_lane _ _ _ _ _ O B M P) as [Z|Z];[now left|].
 right. exists q. exact (conj B (conj Sent (conj E Z))).
Qed.
Theorem compare init env s j a n m x y :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 a<>0 -> issued (fst(s j)) n a x -> issued (fst(s j)) m a y ->
 n=m /\ (x=y \/ clash (fst(s j)) n).
Proof.
 intros L N A X Y.
 pose proof (same _ _ _ _ _ _ _ _ _ L N A X Y) as T. subst m. split;[reflexivity|].
 destruct X as [X|X],Y as [Y|Y].
 - left. exact (arithmetic _ _ _ _ _ _ _ _ _ L N X Y).
 - contradiction (distinct _ _ _ _ _ _ _ _ _ L N X Y).
 - contradiction (distinct _ _ _ _ _ _ _ _ _ L N Y X).
 - exact (memory _ _ _ _ _ _ _ _ _ L N X Y).
Qed.
End PipelineWriteConflict.
