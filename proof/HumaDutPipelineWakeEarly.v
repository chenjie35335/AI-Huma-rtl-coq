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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepLifeWindow.

From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent HumaDutStateNextProducer
 HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutEdge HumaDutPriority HumaDutRobDonePhysical HumaDutRobDoneRecovery
 HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuAge HumaDutNpcDeepLdIqVersion HumaDutNpcDeepTagUnited
 HumaDutFrontRetired HumaDutStqDataVersion HumaDutWbRobNonzero.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutNpcDeepTagMarked
 HumaDutPipelineCarryAge HumaDutCsrPathIqMoveIdle HumaDutNpcDeepLdIqLsuVersion
 HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldOnceEdge HumaDutCsrPathIqPairUnique
 HumaDutRobDoneOrigin.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutStqFastHistory
 HumaDutStqFastTypeQBHeldWaiting HumaDutWbRobCommit HumaDutStqDataProducer HumaDutArbReplay.
From Huma Require Import HumaDutStqFastTypeQBHeldTime.
Module PipelineWakeEarly.
Import WbRobRetained StqDataVersion NpcDeepLdIqLsuConsistent StqFastTypeQBWakeStart.
Definition interval (s:nat->IFF) p a v n :=
 (p<=a)%nat -> forall y,(p<=y<=S a)%nat -> owner s y v n.
Lemma stable init env s j i t m p n r z k :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (0<p<k /\ k<j)%nat ->
 let v:=version (fst(s j)) j i r in snd v<>0 ->
 StateNextProducer.mem_result (fst(s p)) n (snd v) z ->
 interval s p t (snd v) n -> permitted (fst(s p)) n ->
 NpcDeepLdIqLsuStable.stable s p k (snd v) (fst v).
Proof.
 intros L E I N D R T v NZ M O U.
 destruct (lt_dec t p) as [P|P].
 - destruct (NpcDeepLdIqLsuVersion.earlier init env s j i t m p n r z L E I N D R ltac:(lia)
      NZ M) as (a&b&A&Y).
   pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
   destruct (NpcDeepLdIqLsuAge.retired_after init env s j i (S t) m (S a) b p n (snd v) z L N E G Y ltac:(lia) A M)
     as (h&d&Time&Ev&W&Idx&Live).
   pose proof (bounded (fst(s j)) j i r) as H0. fold v in H0.
   pose proof (proj1 (proj1 A)) as V0.
   exact (NpcDeepLdIqLsuConsistent.stable init env s (S j) h d n (S a) p (snd v) z p k (fst v)
       L N ltac:(lia) Ev W Idx Live ltac:(lia) M U ltac:(lia)).
 - specialize (O ltac:(lia)).
   pose proof (proj1 (proj1 D)) as TJ.
   pose proof (NpcDeepLdIqVersion.generation _ _ _ _ _ _ _ L E I N D) as G.
   destruct (CsrPathIqMoveIdle.original _ _ _ p n (prefix _ _ _ _ p L ltac:(lia))
    ltac:(lia) (proj1 (proj1 (O p ltac:(lia))))) as (a&b&x&f&A&_).
   pose proof (proj1 (proj1 A)) as V0.
   pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N))) as Dir.
   pose proof (NpcDeepTagMarked.source init env s (S t) (S a) n b
     (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(intros y Y;apply Dir;lia) ltac:(lia) (proj2 A)) as H.
   assert (Res:forall y,(p<=y<=S t)%nat -> RobRecover.resident (fst(s y)) n)
     by (intros y Y;exact (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (O y Y)))))).
   assert (B:unallocated s (S(S a)) (S t) n).
   { intros y Y. destruct (lt_dec y p).
     - apply (proj2 (proj2 (proj1 A)));lia.
     - destruct (Res y ltac:(lia)) as [V W]. exact (NpcDeepLifeWindow.occupied _ _ _ _ _
         (prefix _ _ _ _ (S y) L ltac:(lia)) ltac:(lia) W V). }
   specialize (H B (Res (S t) ltac:(lia))).
   destruct (NpcDeepLdIqLsuAge.retired_span init env s j i (S t) m (S a) b p n (snd v) z (S t)
      L N E G ltac:(left;lia) ltac:(lia) H M) as (h&d&Time&Ev&W&Idx&Live).
   pose proof (bounded (fst(s j)) j i r) as H0. fold v in H0.
   exact (NpcDeepLdIqLsuConsistent.stable init env s (S j) h d n (S a) p (snd v) z p k (fst v)
       L N ltac:(lia) Ev W Idx Live ltac:(lia) M U ltac:(lia)).
Qed.

Lemma extend init env s j p t v n :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<p<j /\ t<j)%nat -> interval s p t v n ->
 StqFastTypeQBHeldTime.ready env s (S t) j ->
 StqFastTypeQBHeldOnceEdge.quiet s (S(S t)) j v ->
 StqFastTypeQBHeldTime.ready env s p j /\
 StqFastTypeQBHeldOnceEdge.quiet s (S p) j v.
Proof.
 intros L N T O R Q.
 assert (Y:StqFastTypeQBHeldTime.ready env s p j).
 { intros y B. destruct (le_dec (S t) y) as [G|G];[apply R;lia|].
   destruct (RobOrigin.back _ _ _ _ _ (prefix _ _ _ _ (S y) L ltac:(lia))
    (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (O ltac:(lia) (S y) ltac:(lia))))))) as [U [W _]].
   exact (conj U W). }
 split;[exact Y|]. intros u H m A F E.
 destruct (lt_dec (S t) u) as [X|X];[exact (Q u ltac:(lia) m A F E)|].
 destruct (O ltac:(lia) u ltac:(lia)) as [[B V] _].
 destruct (CsrPathIqPairUnique.next init env s j u n m L N ltac:(lia)
   (StqFastTypeQBHeldSeedOwner.rst _ _ (proj1 (Y u ltac:(lia))))
   (StqFastTypeQBHeldSeedOwner.rst _ _ (proj1 (Y (S u) ltac:(lia))))
   B A (eq_trans V (eq_sym E))) as [-> Eq]. congruence.
Qed.

Theorem read init env s j i t m p n r z k :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (0<p<k /\ t<k)%nat ->
 let v:=version (fst(s j)) j i r in 0<snd v<128 -> (k<fst v)%nat ->
 StateNextProducer.issued (fst(s p)) n (snd v) z ->
 interval s p t (snd v) n ->
 (StateNextProducer.mem_result (fst(s p)) n (snd v) z -> permitted (fst(s p)) n) ->
 StqFastTypeQBHeldWaiting.covers env s (fst v) ->
 StqFastTypeQBHeldTime.ready env s (S t) (fst v) ->
 StqFastTypeQBHeldOnceEdge.quiet s (S(S t)) (fst v) (snd v) ->
 StqDataProducer.from_sources (fst(s k)) (snd v) (ArbReplay.replay s (snd v) k)=fetch s v.
Proof.
 intros L E I N D R T v V J M O U C Ready Quiet.
 pose proof (bounded (fst(s j)) j i r) as B. fold v in B.
 pose proof (prefix _ _ _ _ (S (fst v)) L ltac:(lia)) as H.
 destruct (extend init env s (fst v) p t (snd v) n (DutEdge.previous _ _ _ _ H) (proj1 C)
   ltac:(lia) O Ready Quiet) as [Y Q].
 assert (Act:StqFastHistory.active s p (fst v)).
 { intros y W. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ y L ltac:(lia))).
   destruct (le_dec y t);[exact (proj1 (Y y ltac:(lia)))|].
   exact (NpcDeepLdIqVersion.power init env s j i t m L E I N D y ltac:(lia)). }
 assert (X:NpcDeepLdIqLsuStable.stable s p k (snd v) (fst v)).
 { destruct M as [M|M];[exists p,n,z;split;[lia|left;exact M]|].
   exact (stable init env s j i t m p n r z k L E I N D R ltac:(lia) ltac:(fold v;lia) M O (U M)). }
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as K.
 rewrite <- (StqDataProducer.history _ _ _ _ _ K V),
   (StqDataProducer.edge _ _ _ _ (snd v) K (proj1 (Y k ltac:(lia))) ltac:(lia)),
   StqDataProducer.forward_value.
 exact (NpcDeepLdIqLsuStable.transfer init env s p k (snd v) (fst v) H C ltac:(lia) V Y Act Q X).
Qed.
End PipelineWakeEarly.
