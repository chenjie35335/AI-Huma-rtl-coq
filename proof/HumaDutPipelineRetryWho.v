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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteValid HumaDutPipelineWriteAgain
 HumaDutPipelineWriteInput HumaDutPipelineWriteHold.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryLatch HumaDutPipelineWriteCache
 HumaDutPipelineWritePort HumaDutRobFlags HumaDutWbRobRetained.
Import WbRobRetained PipelineRetryLatch.
From Huma Require Import HumaDutPipelineRetryCause.
From Huma Require Import HumaDutPipelineRetryDescent HumaDutPipelineWriteHandoff
 HumaDutPipelineWriteSpell.
Import PipelineRetryDescent.
From Huma Require Import HumaDutPipelineRetryBank.
From Huma Require Import HumaDutPipelineRetryGap HumaDutPipelineWriteFourth HumaDutPipelineWriteCause HumaDutPipelineDcw HumaDutPipelineWriteWinner.
Module PipelineRetryWho.
Lemma packet d st i:observed d st -> (14<=i<18)%nat -> issue st i=true ->
 exists q,PipelineWritePort.packet (word st (id (PipelineWriteCache.slot i))) q.
Proof.
 intros H I Y. destruct (PipelineRetryCause.check _ I) as (_&X&Z0&_).
 destruct (PipelineWriteAgain.verify _ I) as (_&A&B&C&D&E&_).
 unfold issue in Y.
 pose proof (proj1 (high _ _ H _ _ _ A (width_of _ _ _ C) B Y)) as Y1.
 pose proof (proj2 (high _ _ H _ _ _ C (width_of _ _ _ E) D Y1)) as Y2.
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ Z0 (RobFlags.bit_at _ _ H _ X))) in Y2.
 pose proof (proj1 (Bus.good_tap _ _ H 1 _ ltac:(lia) X)) as R.
 apply negb_true_iff in Y2. apply Z.eqb_neq in Y2.
 eexists. split;[|reflexivity].
 change (pick st 1 (t (PipelineWriteCache.slot i) 32 31)=0).
 change (0<=pick st 1 (t (PipelineWriteCache.slot i) 32 31)<2) in R. lia.
Qed.
Lemma pending_before init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 waiting (fst(s(S j))) i=true -> pending (fst(s j)) i=true.
Proof.
 intros L I Y.
 destruct (PipelineWriteInput.queued _ _ _ _ _ _ L I (proj1 (PipelineWriteHold.verify _ I)) Y) as (_&J&U).
 destruct (PipelineWriteInput.current _ _ _ _ (DutEdge.previous _ _ _ _ L) J) as (e&V&R&X).
 apply orb_true_iff. destruct (PipelineWriteHold.step _ _ _ V R X I U) as [Z0|Z0].
 - right;exact (proj1 (unused _ _ _ V I Z0)).
 - left;assumption.
Qed.
Definition launch st aft i:=exists q, PipelineWriteHandoff.fresh st aft i q /\
 PipelineWriteWinner.code aft i=4 /\ issue aft i=true.
Definition collision st aft i:=pending st i=true /\ fresh st i=true /\ waiting aft i=true.
Definition hazard st aft i:=refill st aft i /\ flag st 185496=true /\ flag st 177699=true /\ PipelineRetryBank.same st i.
Lemma decode init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 boundary (fst(s j)) (fst(s(S j))) i ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 launch st aft i \/ collision st aft i \/ hazard st aft i.
Proof.
 intros L I [[F P]|R];cbv zeta.
 - apply orb_true_iff in P as [P|P].
   + right;left. exact (conj (pending_before _ _ _ _ _ L I P) (conj F P)).
   + left. destruct (Frame.at_edge _ _ _ _ L) as [d H].
     destruct (packet _ _ _ H I P) as [q Q].
     destruct (PipelineWriteCause.accepted _ _ _ _ _ _ L I Q) as [A|[G _]].
     * exists q. split;[split;[exact A|exact (PipelineWriteFourth.actual _ _ _ _ _ _ L I Q F)]|].
       exact (conj (PipelineDcw.fired _ _ _ _ _ L I (proj1 A)) P).
     * unfold fresh in F. congruence.
 - right;right. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   exact (conj R (PipelineRetryBank.matching _ _ H i I (proj1 (proj2 R)))).
Qed.
Theorem pressure init env s j i q k r:DutTrace.legal init env s j -> (14<=i<18)%nat ->
 PipelineWriteSpell.blocked env s i q k r -> (k+(i-13)<r /\ r<=j)%nat ->
 exists t l,(k<=t<k+(i-13) /\ 14<=l<=i)%nat /\
 let st:=fst(s t) in let aft:=fst(s(S t)) in
 launch st aft l \/ collision st aft l \/ hazard st aft l.
Proof.
 intros L I B T. destruct (PipelineRetryGap.precise _ _ _ _ _ _ _ _ L I B T) as (t&l&X&Y).
 exists t,l. split;[exact X|]. exact (decode init env s t l (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia) Y).
Qed.
End PipelineRetryWho.
