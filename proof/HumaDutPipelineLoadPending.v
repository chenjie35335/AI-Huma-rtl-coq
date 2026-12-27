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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.
From Huma Require Import HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuConsistent
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutPipelineWriteConflict
 HumaDutPipelineWriteIndex HumaDutStqFastTypeQPlain HumaDutExLoadQueue HumaDutWbRobRetained
 HumaDutStateNextProducer HumaDutCsrPathIqLoadResult HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineWriteOverlap HumaDutPipelineWriteHistory
 HumaDutNpcDeepLdIqRpUnique HumaDutPipelineAgUnique HumaDutNpcDeepLdAg HumaDutNpcDeepLdWindow
 HumaDutLdOwnerRead HumaDutNpcDeepLdKeep HumaDutPipelineWriteEvidence HumaDutPipelineWriteCollision.
Module PipelineLoadPending.
Import PipelineWriteOverlap NpcDeepLdIqLsuPairs.
Section Origin.
Variables (init:State) (env:nat->State) (s:nat->IFF) (h:nat).
Hypotheses (L:DutTrace.legal init env s h) (N:StqFastTypeQPlain.no_atomic s h).
Lemma exclusive j q:(0<j<h)%nat -> PipelineLoadUnique.single (fst(s j)) q.
Proof.
 intro J. pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 assert (U:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b H;apply N;lia).
 exact (PipelineLoadUnique.separated _ (PipelineAgUnique.separated _ _ _ _ P U ltac:(lia))
    (NpcDeepLdIqRpUnique.excludes _ _ _ _ (DutEdge.previous _ _ _ _ P)
      ltac:(intros a b H;apply N;lia) ltac:(lia))
    (NpcDeepLdIqRpUnique.cross _ _ _ _ P U ltac:(lia)) q).
Qed.
Lemma history j q : (0<j<=h)%nat ->
 PipelineWriteEvidence.replies (fst(s j)) q -> pending s q j.
Proof.
 intros J (i&l&[I [U Ne]]&A&B).
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as P.
 destruct (PipelineWriteHistory.origin _ _ _ _ _ _ P I ltac:(lia) A) as [k K].
 destruct (PipelineWriteHistory.origin _ _ _ _ _ _ P U ltac:(lia) B) as [p R].
 destruct (Nat.lt_trichotomy k p) as [T|[T|T]].
 - exists k,p,i,l. split;[lia|]. exact (conj A (conj B (conj K R))).
 - subst p. destruct K as [Z [[_ [V X]] _]],R as [_ [[_ [W Y]] _]].
   destruct k as [|k];[lia|]. exfalso.
   apply (NpcDeepLdIqRpUnique.direct init env s k i
     (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
     ltac:(intros a b H;apply N;lia) ltac:(lia) I V).
   exists l. split;[exact U|]. split;[congruence|]. exact (conj W (eq_trans Y (eq_sym X))).
 - exists p,k,l,i. split;[lia|]. exact (conj B (conj A (conj R K))).
Qed.
Lemma prior j q: (S(S j)<=h)%nat -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s(S(S j)))) q=true ->
 NpcDeepLdKeep.state (fst(s(S(S j)))) q=9 -> (0<j)%nat.
Proof.
 intros J Q V B. pose proof (WbRobRetained.prefix _ _ _ _ (S(S j)) L J) as P.
 pose proof (NpcDeepLdIqLsuBack.prior _ _ _ _ _ P Q V B) as T.
 exact (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ (DutEdge.previous _ _ _ _ P) Q (proj1 (andb_prop _ _ T)))).
Qed.
Definition clear p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 ~pending s q (S j).
Theorem reduce p n : (p<=h)%nat -> clear p n -> PipelineLoadUnique.conditions s p n.
Proof.
 intros T C j q J Q V I B. specialize (C j q J Q V I B). subst p.
 pose proof (prior _ _ T Q V B) as P. split;[apply exclusive;lia|].
 intro D. apply C. exact (history (S j) q ltac:(lia) D).
Qed.
Theorem compare p a n m x y : (p<h)%nat -> a<>0 ->
 StateNextProducer.issued (fst(s p)) n a x -> StateNextProducer.issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s p)) q=9 /\ pending s q (S j)).
Proof.
 intros T A X Y. pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as P.
 destruct (PipelineWriteCollision.compare _ _ _ _ _ _ _ _ _ P ltac:(intros a0 i H;apply N;lia) A X Y)
   as [E [D|(j&q&J&Q&V&I&B&C)]];[exact (conj E (or_introl D))|].
 subst p. split;[exact E|]. right. exists j,q. refine (conj eq_refl (conj Q (conj V (conj I (conj B _))))).
 destruct C as [(i&R&W&Z&F)|(i&l&G&U&D&_)].
 - exfalso. exact (NpcDeepLdIqRpUnique.direct _ _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ P))
    ltac:(intros a0 b H;apply N;lia) (prior j q ltac:(lia) Q V B) R W F).
 - apply history;[lia|]. exists i,l. auto.
Qed.
End Origin.
End PipelineLoadPending.
