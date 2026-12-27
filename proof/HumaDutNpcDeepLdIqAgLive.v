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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutLdOwnerHistory.

From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdWindow HumaDutLdOwnerRead
 HumaDutStqFastTypeQPlain.
Import NpcDeepLdIqOrigin NpcDeepLdWindow.
From Huma Require Import HumaDutNpcDeepLdIqUnique.

From Huma Require Import HumaDutNpcDeepLdArmed.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard.
Import LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqCard.

From Huma Require Import HumaDutNpcDeepLdIqFit.

From Huma Require Import HumaDutNpcDeepLdIqPicker HumaDutNpcDeepLdIqFree.

From Huma Require Import HumaDutWbRobOwned.
Import WbRobRetained NpcDeepLdWindow.

From Huma Require Import HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqRelease
 HumaDutNpcDeepLdIqReturn HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutWbRobResident
 HumaDutLdOwnerRead HumaDutLdOwnerHistory.
From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqAgFeed HumaDutNpcDeepLdArmed
 HumaDutStqFastGate HumaDutStqDataMerge HumaDutCsrPathIqLoadPending HumaDutStateNextLocal
 HumaDutNpcDeepLdKeep.
Module NpcDeepLdIqAgLive.
Theorem age init env s j i a :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (12<=i<16)%nat -> StqDataMerge.hit (fst(s j)) a (StqFastGate.feed i)=true ->
 (0<j)%nat ->
 exists q n,0<=q<64 /\ NpcDeepLdKeep.state (fst(s j)) q=1 /\ present s q j=true /\
 LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ StateNextLocal.active (fst(s j)) n /\ recorded_tag (fst(s j)) n=a /\ NpcDeepLdArmed.issued env s j q.
Proof.
 intros L B I X0 J.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct j as [|j];[lia|].
 destruct (NpcDeepLdIqAgFeed.source _ _ _ _ _ _ K I X0) as (h&m&V&Tag).
 set (q:=NpcDeepLdIqOrigin.addr (fst(s(S h))) m) in *.
 assert (Q:0<=q<64) by (exact (bitSlice_bounds 0 6 _)).
 assert (Iso:NpcDeepLdIqUnique.isolated s (S(S j))).
 { apply (NpcDeepLdIqActiveAge.reduce _ _ _ _ L B). apply NpcDeepLdIqRelease.reduce.
   exact (proj2 (NpcDeepLdIqReturn.maintained _ _ _ _ L B
     (PipelineJoint.sufficient _ _ _ _ L B (proj1 (PipelineCoverage.combined _ _ _ _ L B))))). }
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L B Iso Q) as Active.
 assert (Guard:NpcDeepLdIqGuard.local env s (S(S j))).
 { apply (NpcDeepLdIqCard.reduce _ _ _ _ L). apply (NpcDeepLdIqFit.reduce _ _ _ _ L).
   apply (NpcDeepLdIqFree.reduce _ _ _ _ L). exact (NpcDeepLdIqPicker.reduce _ _ _ _ L Iso). }
 destruct (NpcDeepLdIqGuard.launched _ _ _ _ L Guard (S j) ltac:(lia) q Q (S h) m ltac:(lia) V) as [T U0].
 pose proof (proj1 (NpcDeepLdArmed.aligned _ _ _ _ _ K Q U0)) as P.
 set (n:=Z.to_nat (LdOwnerRead.index (fst(s(S j))) q)).
 assert (E:LdOwnerRead.index (fst(s(S j))) q=Z.of_nat n).
 { unfold n. rewrite Z2Nat.id;[reflexivity|]. unfold LdOwnerRead.index. apply Z.mod_pos_bound;lia. }
 exists q,n. split;[exact Q|]. split;[exact (NpcDeepLdArmed.armed _ _ _ _ _ K Q U0)|].
 split;[exact P|]. split;[exact E|].
 split;[exact (CsrPathIqLoadPending.pending _ _ _ _ _ _ L ltac:(intros t m0 M;apply B;lia) J Q P E)|].
 destruct (generation _ _ _ _ q (S j) n L ltac:(lia) Q Active P E) as (k&W&Live&_).
 rewrite (recent _ _ _ _ W) in T. inversion T;subst k.
 pose proof (proj1 (allocation _ _ _ _ _ _ _ K Q W E)) as N.
 split;[|exact U0].
 destruct V as (D&[F F0]&Y0&Y1).
 destruct (proj2 (proj1 Guard (S h) ltac:(lia)) m (conj F F0) (proj1 (proj1 Y1)) Q) as [_ Y].

 pose proof (LdOwnerHistory.reconstructed _ _ _ _ _ K Q) as Ze. unfold LdOwnerHistory.provenance in Ze. rewrite (recent _ _ _ _ W) in Ze.
 change (LdOwnerHistory.dispatched (fst(s(S h))) q=LdOwnerOrigin.assigned (fst(s(S h))) m) in Y. rewrite <-Ze in Y.
 assert (Issued:WbRobOwned.issued s h n m) by exact (conj F (eq_trans (f_equal (@fst Z Z) (eq_sym Y)) E)).
 assert (Resident:WbRobResident.resident s h (S j) n).
 { intros [|t] R;[lia|].
   assert (Present:present s q (S t)=true).
   { destruct W as (X&G&_&C). destruct (Nat.eq_dec t (S h)) as [->|U];[exact G|apply C;lia]. }
   pose proof (f_equal (@fst Z Z) (older _ _ _ _ _ _ (S t) K Q W ltac:(lia))) as X.
   destruct (generation _ _ _ _ q (S t) n L ltac:(lia) Q Active Present (eq_trans X E)) as (_&_&LiveQ&_).
   exact LiveQ. }
 rewrite (WbRobOwned.path init env s h (S j) n m K ltac:(lia) N Issued Resident Live (S j) ltac:(lia)).
 exact Tag.
Qed.
Theorem owner init env s j i a :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (12<=i<16)%nat -> StqDataMerge.hit (fst(s j)) a (StqFastGate.feed i)=true ->
 (0<j)%nat ->
 exists q n,0<=q<64 /\ NpcDeepLdKeep.state (fst(s j)) q=1 /\ present s q j=true /\
 LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ StateNextLocal.active (fst(s j)) n /\ recorded_tag (fst(s j)) n=a.
Proof.
 intros L N I H J. destruct (age _ _ _ _ _ _ L N I H J) as (q&n&A&B&C&D&E&F&_).
 exists q,n. exact (conj A (conj B (conj C (conj D (conj E F))))).
Qed.
End NpcDeepLdIqAgLive.
