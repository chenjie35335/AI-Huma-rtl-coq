From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteVolume HumaDutPipelineFillView HumaDutPipelineFillRun
 HumaDutPipelineFillSpan HumaDutPipelineFillDelay HumaDutPipelineFillAxi HumaDutPipelineFillLlc.
Import PipelineWriteVolume PipelineFillView.

From Huma Require Import HumaDutPipelineWriteRun.
Module PipelineWriteBacklog.
Import PipelineWriteRun.
Definition same_line (s:nat->IFF) a n := forall t,(a<t<a+n)%nat ->
 word (fst(s t)) 185709=word (fst(s a)) 185709 /\ PipelineFillSpan.stalled_at (fst(s t)).
Definition delayed (s:nat->IFF) a n:=span s a n /\ same_line s a n /\
 (forall t,(a<=t /\ t+1<a+n)%nat -> PipelineFillAxi.size (fst(s t))=0) /\
 (forall t,(a<=t /\ t+3<a+n)%nat ->
   PipelineFillLlc.silent (fst(s t)) /\ PipelineFillAxi.incoming (fst(s(S t)))=false).
Lemma consequence init env s h a n: DutTrace.legal init env s h -> (a+n<=S h)%nat ->
 span s a n -> delayed s a n.
Proof.
 intros L T H.
 pose proof (WbRobRetained.prefix _ _ _ _ (a+n-1)%nat L ltac:(lia)) as K.
 destruct n as [|n].
 { split;[exact H|]. unfold same_line. repeat split;intros;lia. }
 assert (V:forall t,(a<=t<=a+S n-1)%nat -> held (fst(s t))) by (intros;apply H;lia).
 split;[exact H|]. split.
 - intros t Y. exact (PipelineFillRun.continuous _ _ _ _ a K V t ltac:(lia)).
 - split.
   + intros t Y. exact (PipelineFillDelay.fifo _ _ _ _ a K V t ltac:(lia)).
   + intros t Y. split.
     * exact (PipelineFillDelay.silent _ _ _ _ a K V t ltac:(lia)).
     * exact (PipelineFillDelay.llc _ _ _ _ a K V (S t) ltac:(lia)).
Qed.
Definition run s u i:=exists a n,
 (S u<=a /\ a+n<=u+7 /\ (i=14 -> n=6) /\ (i=15 -> n=3) /\ (i=16 -> n=2))%nat /\ delayed s a n.
Theorem pressure init env s h u i:DutTrace.legal init env s h -> (u+6<=h)%nat ->
 (14<=i<17)%nat -> cost s u i -> run s u i.
Proof.
 intros L H I C. destruct (uninterrupted s u i C I) as (a&n&T&D).
 exists a,n. split;[exact T|]. exact (consequence _ _ _ _ a n L ltac:(lia) D).
Qed.
Theorem six init env s h u:DutTrace.legal init env s h -> (u+6<=h)%nat ->
 cost s u 14 -> delayed s (S u) 6.
Proof.
 intros L H C. destruct (pressure _ _ _ _ u 14 L H ltac:(lia) C) as (a&n&T&D).
 replace (S u) with a by lia. replace 6%nat with n by lia. exact D.
Qed.
End PipelineWriteBacklog.
