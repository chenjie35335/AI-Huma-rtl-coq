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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineWriteWindow HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteHandoff.
Import PipelineWriteHandoff.
From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep
 HumaDutLdOwnerRead.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutPipelineWriteOverlap HumaDutPipelineLoadPending
 HumaDutStateNextProducer HumaDutNpcDeepLdAg HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineWriteChain HumaDutPipelineWriteLoss HumaDutPipelineRetryTrail
 HumaDutPipelineRetry HumaDutPipelineRetryEntry HumaDutPipelineRetryKept HumaDutPipelineWriteOverlap.
Import PipelineWriteChain.
Module PipelineWritePressure.
Definition occupied st q i:=PipelineRetry.pending st i=true /\ kept st i q.
Definition waiting (s:nat->IFF) q t:=exists i,(14<=i<18)%nat /\ occupied (fst(s t)) q i.
Definition offered st:=flag st 185496 || existsb (PipelineRetryEntry.fresh st) (seq 14 4).
Definition pressure (s:nat->IFF) a:=existsb (fun t=>offered (fst(s t))) (seq a 5).
Lemma traffic s a i:(14<=i<18)%nat -> pressure s a=false -> ~PipelineRetryTrail.pressure s i a (a+5).
Proof.
 intros I E (t&T&[F|(m&J&F)]); apply Bool.diff_true_false; rewrite <-E;symmetry;unfold pressure;
   apply existsb_exists;exists t;split;[apply in_seq;lia|unfold offered;apply orb_true_iff|apply in_seq;lia|unfold offered;apply orb_true_iff].
 - left;exact F.
 - right;apply existsb_exists;exists m;split;[apply in_seq;lia|exact F].
Qed.
Definition uninterrupted (s:nat->IFF) q k j:=
 (forall t,(k<=t<j)%nat -> waiting s q t) /\
 (forall a,(k<=a /\ a+5<j)%nat -> pressure s a=true) /\
 (forall a,(k<=a /\ a+4<j)%nat -> ~(forall t,(a<=t<a+4)%nat -> PipelineRetry.quiet (fst(s t)))).
Lemma active init env s q k j:DutTrace.legal init env s j -> (0<k)%nat ->
 continuous s q k j -> uninterrupted s q k j.
Proof.
 intros L K C. assert (W:forall t,(k<=t<j)%nat -> waiting s q t).
 { intros t T. destruct (C _ T) as (i&I&X). exists i. split;[exact I|].
   exact (conj (PipelineRetryKept.kept _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia)) I ltac:(lia) X) X). }
 split;[exact W|]. split.
 - intros a A. destruct (W (a+5)%nat ltac:(lia)) as (i&I&F&_).
   destruct (pressure s a) eqn:P;[reflexivity|].
   pose proof (PipelineRetryTrail.drained _ _ _ _ i a L I ltac:(lia) (traffic _ _ _ I P)) as D.
   exfalso;exact (Bool.diff_true_false (eq_trans (eq_sym F) D)).
 - intros a A T. destruct (W (a+4)%nat ltac:(lia)) as (i&I&F&_).
   pose proof (PipelineRetry.cleared _ _ _ a (WbRobRetained.prefix _ _ _ _ (a+4)%nat L ltac:(lia)) T i I) as D.
   exfalso;exact (Bool.diff_true_false (eq_trans (eq_sym F) D)).
Qed.
Definition exposure env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u<t /\ t<p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\ NpcDeepLdFlush.killed (fst(s u)) q=true /\
 (forall b,(k<=b<t)%nat -> ~PipelineWriteWindow.interrupt (fst(s b)) q) /\
 uninterrupted s q k j.
Lemma reduce init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> PipelineWriteOverlap.pending s q j -> exposure env s q j.
Proof.
 intros L N Q K.
 destruct (PipelineWriteLoss.connect _ _ _ _ _ L N Q K) as (p&P&(k&i&l&t&u&[I [U T]]&B&A&R&Y&Z)&C).
 exists k,p,i,l,t,u. split;[lia|].
 refine (conj B (conj A (conj R (conj Y (conj Z _))))).
 exact (active _ _ _ q k j L ltac:(pose proof (proj1 (proj1 B));lia)
    (joined _ _ _ _ _ (segment _ _ _ _ _ _ I B) C)).
Qed.
Definition clear env (s:nat->IFF) p n := forall j q,p=S(S j) -> 0<=q<64 -> NpcDeepLdAg.sent (fst(s p)) q=true ->
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n -> NpcDeepLdKeep.state (fst(s p)) q=9 ->
 ~exposure env s q (S j).
Lemma sufficient init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineLoadPending.clear s p n.
Proof.
 intros L N T C j q J Q V I B X. apply (C _ _ J Q V I B).
 exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros u b P;apply N;lia) Q X).
Qed.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 StateNextProducer.issued (fst(s p)) n a x -> StateNextProducer.issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
   LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s p)) q=9 /\ exposure env s q (S j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineLoadPending.compare _ _ _ _ L N p a n m x y T A X Y) as [D [E|(j&q&J&Q&V&I&B&C)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj Q (conj V (conj I (conj B _))))).
   exact (reduce _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) ltac:(intros u b P;apply N;lia) Q C).
Qed.
End PipelineWritePressure.
