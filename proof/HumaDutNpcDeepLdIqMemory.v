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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutWbRobEnqueue HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepLdWindow HumaDutStqFastTypeQPlain.
Import NpcDeepLdWindow.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

Import StqWrite.

From Huma Require Import HumaDutGprIqRequest HumaDutWbRobNonzero HumaDutNpcDeepLdBrLive
 HumaDutFrontRetired HumaDutNpcDeepTagUnited.

From Huma Require Import HumaDutWbRobOwner.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdIqSc
 HumaDutNpcDeepPartSource HumaDutWbRobEnqueue HumaDutNpcDeepLdBound.

From Huma Require Import HumaDutNpcDeepLdMask HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutSqNextMonitors
 HumaDutExLoadQueue HumaDutNpcDeepLdIqBlock HumaDutNpcDeepLdIqRelease HumaDutNpcDeepLdIqReturn HumaDutPipelineCoverage
 HumaDutPipelineJoint HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutLdOwnerOrigin.
Module NpcDeepLdIqMemory.
Import NpcDeepLdIqBlock.
Definition read_ld st n := exists r q, In r SqNextSensors.ports /\ LdOwnerLive.routes st r q /\
 StqWrite.flag_of st (SqNextSensors.grant r)=true /\
 0<=q<64 /\ LdOwnerRead.index st q=Z.of_nat n.
Lemma sent d st r q: observed d st -> In r SqNextSensors.ports -> LdOwnerLive.routes st r q ->
 StqWrite.flag_of st (SqNextSensors.grant r)=true -> NpcDeepLdAg.sent st q=true.
Proof.
 intros H I (p&J&Y&->) F.
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) NpcDeepLdMask.check r I) p J) as X.
 unfold NpcDeepLdMask.linked in X. unfold LdOwnerRead.linked in Y. rewrite Y,Z.eqb_refl in X.
 apply existsb_exists in X as (c&M&T).
 unfold NpcDeepLdMask.compatible in T. rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[[A B] C] D].
 pose proof (NpcDeepLdBound.route _ _ H c M ltac:(rewrite A;exact F)) as K.
 unfold ExLoadQueue.address in *. now rewrite B,C,D in K.
Qed.
Theorem kind init env s j n t m :
 DutTrace.legal init env s (S j) -> WbRobNonzero.allocated_lane s j n t m ->
 (n<128)%nat ->
 StqFastTypeQPlain.no_atomic s j -> 
 DutTrace.signal (env j) reset_n_id 1 1 -> (read_ld (fst(s j)) n \/ NpcDeepPartSource.read_sc (fst(s j)) n) ->
 let ty:=LdOwnerOrigin.kind_at (fst(s(S t))) m in ty=5 \/ ty=6 \/ ty=18.
Proof.
 intros L A N B R C. cbv zeta. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof A as [[T [Y U]] V]. unfold WbRobOwner.allocated in Y.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia))) as [d H].
 destruct C as [(r&q&I&X&G&Q&E)|S0].
 - destruct (Frame.at_edge _ _ _ _ P) as [e Z].
   assert (O:NpcDeepLdIqUnique.isolated s j).
   { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ P B).
     apply NpcDeepLdIqRelease.reduce.
     exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ P B
       (PipelineJoint.sufficient _ _ _ _ P B (proj1 (PipelineCoverage.combined _ _ _ _ P B))))). }
   pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ P B O Q) as W.
   pose proof (proj1 (andb_prop _ _ (sent _ _ _ _ Z I X G))) as M.
   destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q j n L ltac:(lia) Q W M E)
    as (k&K&_&J).
   pose proof (proj2 (allocation _ _ _ _ _ _ _ P Q K E)) as A0.
   pose proof (proj1 K) as K0.
   assert (Age:k=S t).
   { destruct (Nat.lt_trichotomy k (S t)) as [Z0|[Z0|Z0]];[|exact Z0|].
     - rewrite (J (S t) ltac:(lia)) in Y. discriminate.
     - rewrite (U k ltac:(lia)) in A0. discriminate. }
   subst k. destruct (NpcDeepLdIqClash.owner _ _ _ _ _ _ _ P Q K E) as [b [B0 D0]].
   rewrite (WbRobEnqueue.same _ _ _ _ _ H B0 V) in D0. tauto.
 - destruct (NpcDeepTagUnited.shared _ _ _ _ P B (FrontRetired.pending _ _ _ _ P B)) as (_&_&W&_).
   right;left. exact (NpcDeepLdIqSc.stored _ _ _ _ _ _ _ P A N
       (NpcDeepLdIqSc.source _ _ _ _ _ P ltac:(lia) (W j ltac:(lia) R) S0)).
Qed.
Theorem excluded init env s j n t m :
 DutTrace.legal init env s (S j) -> WbRobNonzero.allocated_lane s j n t m ->
 StqWrite.flag_of (fst(s(S t))) (GprIqRequest.fire m)=true -> (n<128)%nat ->
 StqFastTypeQPlain.no_atomic s j -> 
 DutTrace.signal (env j) reset_n_id 1 1 -> ~ (read_ld (fst(s j)) n \/ NpcDeepPartSource.read_sc (fst(s j)) n).
Proof.
 intros L A F N B R C.
 pose proof (proj1 (proj1 A)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 exact (rejects _ _ _ H (proj1 (proj1 (proj2 A))) F (kind _ _ _ _ _ _ _ L A N B R C)).
Qed.
End NpcDeepLdIqMemory.
